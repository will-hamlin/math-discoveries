import Trees
import Packing

/-! Count the new free sites produced by a set of branch openings. -/
namespace StoneValues.Trees
open Classical Node Graph
noncomputable section

variable {n l : Nat} {w : Fin n → Nat}
variable {P Q : SetOf (Fin n)} {i : Fin n} {m : Nat}

def group (w : Fin n → Nat) (P : SetOf (Fin n)) (m : Nat) (i : Fin n) :=
  P i ∧ w i=m

def block (l : Nat) (w : Fin n → Nat) (i : Fin n) (v : Node l w) :=
  ∃ j, v=tip i j

def released (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n)) (v : Node l w) :=
  ∃ i, P i ∧ block l w i v

theorem block_size (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    size (block l w i)=w i :=
  named (fun j => tip i j) (by intro j k e; cases e; rfl)
    (by intro x; simp [block,eq_comm])

theorem per_group (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (h : ∀ i, P i → w i=m) : size (released l w P)=size P*m := by
  induction e : size P using Nat.strongRecOn generalizing P with
  | ind d ih =>
    by_cases a : d=0
    · rw [a,Nat.zero_mul]
      apply zero.mpr
      rintro v ⟨i,b,_⟩
      exact (zero.mp (e.trans a)) i b
    obtain ⟨i,u⟩ := pos.mp (show 0<size P by omega)
    let Q := fun j => P j ∧ j≠i
    have s : size P=size Q+1 := remove_size u
    have y := ih (size Q) (by omega) Q (fun _ b => h _ b.1) rfl
    have t : size (released l w P)=size (released l w Q)+size (block l w i) := by
      apply add
      · rintro v ⟨j,z,⟨x,rfl⟩⟩ ⟨b,r⟩
        cases r
        exact z.2 rfl
      · intro v
        constructor
        · rintro ⟨j,g,z⟩
          by_cases f : j=i
          · exact .inr (f ▸ z)
          · exact .inl ⟨j,⟨g,f⟩,z⟩
        · rintro (⟨j,r,z⟩|v)
          · exact ⟨j,r.1,z⟩
          · exact ⟨i,u,v⟩
    rw [t,y,block_size,h i u,←e,s,Nat.add_mul,Nat.one_mul]

theorem price (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (h : ∀ i, P i → 0<w i ∧ w i≤2) :
    size (released l w P)=size (group w P 1)+2*size (group w P 2) := by
  have e : size (released l w P)=
      size (released l w (group w P 1))+size (released l w (group w P 2)) := by
    apply add
    · rintro v ⟨i,g,⟨x,rfl⟩⟩ ⟨j,q,⟨y,r⟩⟩
      cases r
      exact absurd (g.2.symm.trans q.2) (by decide)
    · intro v
      constructor
      · rintro ⟨j,t,u⟩
        have b := h _ t
        by_cases l : w j=1
        · exact .inl ⟨j,⟨t,l⟩,u⟩
        · exact .inr ⟨j,⟨t,by omega⟩,u⟩
      · rintro (⟨j,g,u⟩|⟨j,g,u⟩) <;> exact ⟨j,g.1,u⟩
  rw [e,per_group _ _ _ (m:=1) (fun _ b => b.2),per_group _ _ _ (m:=2) (fun _ b => b.2)]
  omega

theorem affordable (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (h : size (released l w P)≤2) :
    ∀ i, P i → w i≤2 := by
  intro i b
  rw [←block_size l w i]
  exact Nat.le_trans (monotone (fun v u => ⟨i,b,u⟩)) h

theorem choose_groups (w : Fin n → Nat) (P : SetOf (Fin n)) {a b : Nat}
    (x : a≤size (group w P 1)) (y : b≤size (group w P 2)) :
    ∃ Q, sub Q P ∧ (∀ i, Q i → 0<w i ∧ w i≤2) ∧
      size (group w Q 1)=a ∧ size (group w Q 2)=b := by
  obtain ⟨A,s,t⟩ := pick x
  obtain ⟨B,u,v⟩ := pick y
  let Q := fun i => A i ∨ B i
  have parts : group w Q 1=A ∧ group w Q 2=B := by
    constructor
    · funext i; apply propext
      constructor
      · rintro ⟨e,c⟩
        exact e.resolve_right (fun f => by have := (u _ f).2; omega)
      · exact fun h => ⟨.inl h,(s _ h).2⟩
    · funext i; apply propext
      constructor
      · rintro ⟨e,c⟩
        exact e.resolve_left (fun f => by have := (s _ f).2; omega)
      · exact fun h => ⟨.inr h,(u _ h).2⟩
  refine ⟨Q,?_,?_,by rw [parts.1,t],by rw [parts.2,v]⟩
  · exact fun i f => f.elim (fun h => (s _ h).1) (fun h => (u _ h).1)
  · rintro i (h|h)
    · have := (s _ h).2; omega
    · have := (u _ h).2; omega

end
end StoneValues.Trees
