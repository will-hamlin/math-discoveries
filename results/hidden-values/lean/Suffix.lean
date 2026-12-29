import Desk

/-! The first card with a later extra letter cuts off a protected suffix. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section

open Dot
variable {m t j : Nat}

/-- Labels are zero-based. Only a later extra letter blocks the left-to-right sweep. -/
def cut (m t j : Nat) := if t<j ∧ j<m then t else m

theorem within (m t j : Nat) : cut m t j≤m := by unfold cut; split <;> omega

theorem two {V : Type} [Covered V] {P : SetOf V} {a b : V}
    (x : P a) (y : P b) (d : a≠b) : 1<size P := by
  have t := strict (P:=fun v => v=a) (Q:=P) (by rintro v rfl; exact x)
    (x:=b) (Ne.symm d) y
  rwa [unit] at t

theorem absent (i : Fin m) (a : i.val<cut m t j) :
    ¬core (deck m t j) (initial m) 1 (.bonus i) := by
  induction e : i.val using Nat.strongRecOn generalizing i with
  | ind l ih =>
    intro u
    let C := core (deck m t j) (initial m) 1
    have v := fixed (deck m t j) (initial m) 1 (.card i) (.bonus i) u (Or.inl rfl)
    have low : size (linked (deck m t j) C (.card i))≤1 := by
      apply Nat.le_trans _ (Nat.le_of_eq (unit (Dot.bonus i)))
      apply monotone
      rintro y ⟨b,h⟩
      obtain ⟨z,rfl⟩ := (hidden _ _ _ _).mp (core_in y b)
      change names t j i z at h
      by_cases f : z=i
      · rw [f]
      have lt : z.val<i.val := by
        unfold names at h
        unfold cut at a
        split at a <;> omega
      exact (ih _ (by omega : z.val<l) z (by omega) rfl b).elim
    exact Nat.not_le_of_gt v low

def suffix (m t : Nat) : SetOf (Dot m) := fun y => ∃ i, y=.bonus i ∧ t≤i.val

theorem protects (a : t<j) (b : j<m) : Closed (deck m t j) 1 (suffix m t) := by
  rintro x _ ⟨i,rfl,u⟩ h
  cases x with
  | start | plain | bonus => exact h.elim
  | card g =>
    change names t j g i at h
    unfold names at h
    have v : t≤g.val := by omega
    have l : linked (deck m t j) (suffix m t) (.card g) (.bonus g) :=
      ⟨⟨g,rfl,v⟩,Or.inl rfl⟩
    by_cases e : g.val=t
    · let z : Fin m := ⟨j,b⟩
      have r : linked (deck m t j) (suffix m t) (.card g) (.bonus z) :=
        ⟨⟨z,rfl,Nat.le_of_lt a⟩,Or.inr (.inr ⟨e,rfl⟩)⟩
      exact two l r (fun w => (show g≠z by intro e'; have a' := congrArg Fin.val e'; dsimp [z] at a'; omega) (Dot.bonus.inj w))
    · let z : Fin m := ⟨g.val-1,by omega⟩
      have r : linked (deck m t j) (suffix m t) (.card g) (.bonus z) :=
        ⟨⟨z,rfl,show t≤g.val-1 by omega⟩,Or.inr (.inl (show g.val-1+1=g.val by omega))⟩
      exact two l r (fun w => (show g≠z by intro e'; have a' := congrArg Fin.val e'; dsimp [z] at a'; omega) (Dot.bonus.inj w))

theorem remaining (i : Fin m) :
    core (deck m t j) (initial m) 1 (.bonus i) ↔ cut m t j≤i.val := by
  constructor
  · intro u; exact Nat.le_of_not_gt (fun h => absent i h u)
  · intro h
    unfold cut at h
    split at h
    · next s =>
      refine ⟨suffix m t,?_,protects s.1 s.2,i,rfl,h⟩
      rintro _ ⟨w,rfl,_⟩
      exact (hidden _ _ _ _).mpr ⟨w,rfl⟩
    · omega

theorem released (m t j : Nat) : count (deck m t j) (initial m) 1=cut m t j := by
  let f := fun i : Fin (cut m t j) => bonus (m:=m) ⟨i.val,Nat.lt_of_lt_of_le i.isLt (within m t j)⟩
  have inj : ∀ i k, f i=f k → i=k := by
    intro i k h
    unfold f at h
    have b := Dot.bonus.inj h
    have c := congrArg Fin.val b
    exact Fin.ext c
  refine named f inj ?_
  intro x
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨i,rfl⟩ := (hidden _ _ _ _).mp u
    rw [remaining] at v
    exact ⟨⟨i.val,by omega⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(hidden _ _ _ _).mpr ⟨_,rfl⟩,?_⟩
    unfold f
    rw [remaining]
    exact Nat.not_le.mpr i.isLt

theorem outcome (m t j : Nat) :
    lost (deck m t j) (initial m) 1 ↔ cut m t j%2=0 := by
  rw [same_value,one (separate _ _ _),free,released]
  simp

end
end StoneValues.HiddenGame.Desk
