import Separation

/-! On a cylinder one can choose the cut next to any occupied
column. Moving that cut one place gives an equivalent game. -/
open Chain
namespace Circular

theorem back_end (p x : Nat) (xs : List Nat) : back p (xs ++ [x]) = x := by
  induction xs generalizing p <;> simp_all [back]

theorem head_end (p x : Nat) (xs : List Nat) : (xs ++ [x]).headD p = xs.headD x := by
  cases xs <;> rfl

theorem Update.length {r p : Nat} {xs ys : List Nat} (u : Update r p xs ys) :
    xs.length = ys.length := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all [Update]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih u.2.2.2)

theorem update_last {p x y r : Nat} {xs ys : List Nat} :
    Update r p (xs ++ [x]) (ys ++ [y]) ↔ Update x p xs ys ∧
      y < 8 ∧ sub x y ∧ sub (need graph (back p xs) x y) r := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => simp [Update,back]
    | cons z zs =>
      simp [Update]
  | cons z zs ih =>
    cases ys with
    | nil =>
      simp [Update]
    | cons w ws =>
      simp only [List.cons_append,Update,back_cons,head_end,ih]
      grind

theorem turn_rotate {x y : Nat} {xs ys : List Nat} :
    Turn (x::xs) (y::ys) ↔ Turn (xs ++ [x]) (ys ++ [y]) := by
  have e : xs ++ [x] = ys ++ [y] ↔ x = y ∧ xs = ys := by
    constructor
    · intro h
      have k := congrArg (back 0) h
      rw [back_end,back_end] at k
      subst y
      exact ⟨rfl,List.append_cancel_right h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [Turn,Turn,back_end,head_end,update_last]
  simp only [back_cons,List.headD_cons,Update,ne_eq,List.cons.injEq,e]
  grind

theorem unsnoc {xs : List Nat} (h : xs ≠ []) : ∃ ys y, xs = ys ++ [y] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs=[]
    · exact ⟨[],x,by simp [e]⟩
    obtain ⟨ys,y,rfl⟩ := ih e
    exact ⟨x::ys,y,rfl⟩

theorem loss_rotate (x : Nat) (xs : List Nat) :
    Loss (x::xs) ↔ Loss (xs ++ [x]) := by
  induction he : vacancies graph (x::xs) using Nat.strongRecOn generalizing x xs with
  | ind n ih =>
    have same (y : Nat) (ys : List Nat) (g : Turn (x::xs) (y::ys)) :
        Loss (y::ys) ↔ Loss (ys ++ [y]) := by
      have k := (smaller g.1).2 g.2
      rw [he] at k
      exact ih _ k y ys rfl
    rw [Loss,Loss]
    constructor
    · intro h zs u t
      have hn : zs ≠ [] := by
        have ht := u.1.length
        simp at ht
        intro e
        rw [e] at ht
        simp at ht
      obtain ⟨ys,y,rfl⟩ := unsnoc hn
      have g := turn_rotate.mpr u
      exact h _ g ((same y ys g).mpr t)
    · intro h zs u t
      cases zs with
      | nil => exact (show False from u.1)
      | cons y ys => exact h _ (turn_rotate.mp u) ((same y ys u).mp t)

theorem loss_swap (xs ys : List Nat) : Loss (xs ++ ys) ↔ Loss (ys ++ xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,loss_rotate,List.append_assoc,ih]
    simp

end Circular
