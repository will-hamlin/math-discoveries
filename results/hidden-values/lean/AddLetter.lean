import FirstMove

/-! Count exactly which extra letters change the winner at every deck size. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section

open Dot
variable {m t j : Nat}

def change (m t j : Nat) :=
  ¬(lost (deck m m 0) (initial m) 1 ↔ lost (deck m t j) (initial m) 1)

theorem flip (i : j<m) : change m t j ↔ t<j ∧ t%2≠m%2 := by
  unfold change
  rw [outcome,outcome]
  unfold cut
  split <;> split <;> omega

def head (j : Nat) := (0,j+1)
def shift (x : Nat × Nat) := (x.1+1,x.2+1)
def flips : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 =>
    (if n%2=0 then (List.range n).map head else []) ++ (flips n).map shift

theorem membership (m t j : Nat) :
    (t,j) ∈ flips m ↔ j<m ∧ t<j ∧ t%2≠m%2 := by
  induction m generalizing t j with
  | zero => simp [flips]
  | succ n ih =>
    rw [flips,List.mem_append,List.mem_map]
    have tail : (∃ p ∈ flips n, shift p=(t,j)) ↔
        0<t ∧ 0<j ∧ (t-1,j-1) ∈ flips n := by
      constructor
      · rintro ⟨⟨a,b⟩,u,e⟩
        simp only [shift,Prod.mk.injEq] at e
        rw [←e.1,←e.2]
        exact ⟨by omega,by omega,u⟩
      · rintro ⟨v,w,u⟩
        exact ⟨_,u,by simp [shift,Nat.sub_add_cancel (show 1≤t by omega),
          Nat.sub_add_cancel (show 1≤j by omega)]⟩
    rw [tail,ih]
    split
    · simp only [List.mem_map,List.mem_range,head,Prod.mk.injEq]
      constructor
      · rintro (⟨a,e,c,d⟩|y) <;> omega
      · intro h
        by_cases e : t=0
        · exact .inl ⟨j-1,by omega,by omega,by omega⟩
        · exact .inr (by omega)
    · simp only [List.not_mem_nil,false_or]; omega

theorem verdict (m t j : Nat) :
    (t,j) ∈ flips m ↔ t<m ∧ j<m ∧ t≠j ∧ j+1≠t ∧ change m t j := by
  rw [membership]
  by_cases h : j<m
  · rw [flip h]; omega
  · simp [h]

theorem nodup_flips (m : Nat) : (flips m).Nodup := by
  induction m with
  | zero => simp [flips]
  | succ n ih =>
    rw [flips,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · split
      · apply List.pairwise_map.mpr
        apply List.nodup_range.imp
        intro x y d z; simp [head] at z; exact d z
      · simp
    · apply List.pairwise_map.mpr
      apply ih.imp
      rintro ⟨x,y⟩ ⟨a,b⟩ d e
      exact d (by simpa [shift] using e)
    · intro x h y k
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
      split at h
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        simp [head,shift]
      · simp at h

theorem formula (k : Nat) :
    (flips (2*k)).length=k*(k-1) ∧ (flips (2*k+1)).length=k*(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have a : (flips (2*(k+1))).length=(flips (2*k+1)).length := by
      rw [show 2*(k+1)=2*k+1+1 by omega,flips,if_neg (by omega)]
      simp
    have b : (flips (2*(k+1)+1)).length=2*(k+1)+(flips (2*(k+1))).length := by
      rw [flips,if_pos (by omega)]
      simp
    rw [b,a,ih.2,Nat.add_sub_cancel,Nat.mul_comm k (k+1),Nat.mul_comm 2 (k+1),←Nat.mul_add]
    refine ⟨rfl,?_⟩
    exact congrArg (fun x => (k+1)*x) (show 2+k=k+1+1 by omega)

def edits (m : Nat) :=
  (List.range m).flatMap fun t =>
    ((List.range m).filter fun j => decide (t≠j ∧ j+1≠t)).map (fun j => (t,j))

theorem allowed (m t j : Nat) :
    (t,j) ∈ edits m ↔ t<m ∧ j<m ∧ t≠j ∧ j+1≠t := by
  simp [edits,and_assoc]
  constructor
  · rintro ⟨a,h,b,hb,u,v,rfl,rfl⟩
    exact ⟨h,hb,u,v⟩
  · rintro ⟨h,k,u,v⟩
    exact ⟨_,h,_,k,u,v,rfl,rfl⟩

theorem nine : (edits 9).Nodup ∧ (edits 9).length=64 ∧ (flips 9).length=20 := by
  decide +kernel

end
end StoneValues.HiddenGame.Desk
