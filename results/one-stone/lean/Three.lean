import Kernels

/-! Three ordinary values suffice for unbounded growth after adding
one auxiliary stone. The family has two rows and two base positions. -/
namespace Selective

open Many

inductive Pos where
  | done
  | single
  | A (n : Nat)
  | B (n : Nat)
open Pos

def size : Pos → Nat
  | done => 0
  | single => 1
  | A n | B n => n+2

inductive Edge : Pos → Pos → Prop
  | endMove : Edge single done
  | left {n} : Edge (A n) single
  | right {n} : Edge (B n) single
  | zero {n} : Edge (B n) done
  | ab {n i} : i<n → Edge (A n) (B i)
  | ba {n i} : i<n → Edge (B n) (A i)

def three : Arena Pos where
  depth := size
  turn := Edge
  down := by intro x y h; cases h <;> simp only [size] <;> omega
  longest := by
    intro x l
    cases x with
    | done => simp [size] at l
    | single => exact ⟨done,.endMove,rfl⟩
    | A n =>
      cases n with
      | zero => exact ⟨single,.left,rfl⟩
      | succ n => exact ⟨B n,.ab (by omega),rfl⟩
    | B n =>
      cases n with
      | zero => exact ⟨single,.right,rfl⟩
      | succ n => exact ⟨A n,.ba (by omega),rfl⟩

def ordinary : Pos → Nat
  | done | A _ => 0
  | single => 1
  | B _ => 2

def expect (k : Nat) (x : Pos) := if k=0 then ordinary x else size x+1

theorem apart {k i : Nat} {x y : Pos} (l : k≤1) (m : Move three k x 0 i y 0) :
    expect i y ≠ expect k x := by
  cases m with
  | first h =>
    have := Nat.eq_zero_of_le_zero (show i≤0 by omega)
    cases x <;> simp [expect,this,show k=1 by omega,ordinary,size] <;> omega
  | game p h =>
    change Edge _ _ at h
    cases h <;> unfold expect <;> split <;> split <;> simp only [ordinary,size] <;> omega
  | last _ h => omega

theorem all_lower {k v : Nat} {x : Pos} (l : k≤1) (u : v<expect k x) :
    ∃ i y, Move three k x 0 i y 0 ∧ expect i y=v := by
  have opt {i a : Nat} {z w : Pos} (h : Edge z w) (t : i≤a) :
      Move three a z 0 i w 0 := .game t h
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · cases x <;> simp [expect,ordinary] at u
    · exact ⟨0,done,opt .endMove (by decide),by simp [expect,ordinary]; omega⟩
    · by_cases e : v=0
      · exact ⟨0,done,opt .zero (by decide),e.symm⟩
      · exact ⟨0,single,opt .right (by decide),by simp [expect,ordinary]; omega⟩
  · cases x with
    | done =>
      simp [expect,size] at u
      exact ⟨0,done,.first (by decide),by simp [expect,ordinary]; omega⟩
    | single =>
      simp [expect,size] at u
      by_cases h : v=0
      · exact ⟨0,done,opt .endMove (by decide),h.symm⟩
      exact ⟨0,single,.first (by decide),by simp [expect,ordinary]; omega⟩
    | A n =>
      simp [expect,size] at u
      by_cases h : v=0
      · exact ⟨0,A n,.first (by decide),h.symm⟩
      by_cases p : v=1
      · exact ⟨0,single,opt .left (by decide),p.symm⟩
      by_cases q : v=2
      · exact ⟨1,single,opt .left (by decide),q.symm⟩
      exact ⟨1,B (v-3),opt (.ab (by omega)) (by decide),by simp [expect,size]; omega⟩
    | B n =>
      simp [expect,size] at u
      by_cases h : v=0
      · exact ⟨0,done,opt .zero (by decide),h.symm⟩
      by_cases p : v=1
      · exact ⟨0,single,opt .right (by decide),p.symm⟩
      by_cases q : v=2
      · exact ⟨0,B n,.first (by decide),q.symm⟩
      exact ⟨1,A (v-3),opt (.ba (by omega)) (by decide),by simp [expect,size]; omega⟩

theorem values (x : Pos) (k : Nat) (l : k≤1) : V three k x=expect k x := by
  induction eq : k+three.depth x using Nat.strongRecOn generalizing k x with
  | ind n ih =>
    have go {i y} (m : Move three k x 0 i y 0) : V three i y=expect i y := by
      have v := m.down
      exact ih _ (by omega) y i (by cases m <;> omega) rfl
    by_cases h : V three k x<expect k x
    · obtain ⟨i,y,m,e⟩ := all_lower l h
      exact False.elim (miss m ((go m).trans e))
    by_cases e : expect k x<V three k x
    · obtain ⟨i,y,t,m,z⟩ := found e
      have a : t=0 := by cases m <;> omega
      subst t
      exact False.elim (apart l m ((go m).symm.trans z))
    omega

theorem grows (n : Nat) :
    V three 0 (A n)=0 ∧ V three 0 (B n)=2 ∧
    V three 1 (A n)=n+3 ∧ V three 1 (B n)=n+3 := by
  exact ⟨values _ _ (by decide),values _ _ (by decide),
    values _ _ (by decide),values _ _ (by decide)⟩


theorem all_heaps (n k : Nat) (p : 0<k) :
    V three k (A n)=n+k+2 ∧ V three k (B n)=n+k+2 := by
  have sa : V three 1 (A n) + (k-1) ≤ V three k (A n) :=
    step (by omega) _ _
  have sb : V three 1 (B n) + (k-1) ≤ V three k (B n) :=
    step (by omega) _ _
  have a : V three k (A n) ≤ k+(n+2)+0 := ceiling _ _ _ _
  have b : V three k (B n) ≤ k+(n+2)+0 := ceiling _ _ _ _
  have := grows n
  omega

theorem escape :
    (∀ t, Periodic (fun n => count three t (A n))) ∧
    ¬ Periodic (fun n => V three 1 (A n)) := by
  constructor
  · intro t
    have hit (n) (l : t≤n) : count three t (A n)=if t=0 then 0 else 1 := by
      have h := grows n
      have := below three t 0 (A n)
      have := below three t 1 (A n)
      split <;> omega
    refine ⟨t,1,by decide,fun n h => ?_⟩
    exact (hit (n+1) (by omega)).trans (hit n h).symm
  · intro h
    obtain ⟨t,l⟩ := bounded h
    have v : V three 1 (A t)<t := l t
    have := grows t
    omega

end Selective
