import Board

/-! Count the seams where a nonempty column has no common row with
its predecessor. There can be at most one. It can move when fresh
columns are entered but cannot multiply. -/
open Chain
namespace Circular

/-- A break at an empty column's right edge may already have been
counted one column earlier on the new board. -/
def paid (p q x : Nat) := if p = 0 ∧ q &&& x ≠ 0 then 1 else 0

private theorem share {p q x y : Nat} (a : x &&& p ≠ 0)
    (h : sub p q) (g : sub x y) : y &&& q ≠ 0 := by
  obtain ⟨j,hj⟩ := witness a
  obtain ⟨u,v⟩ := (hand _ _ _).mp hj
  exact ne_of_has ((hand _ _ _).mpr ⟨subset.mp g j u,subset.mp h j v⟩)

theorem charge {p q x y z : Nat} (u : sub p q) (v : sub x y)
    (a : sub (need graph p x y) z) :
    gap q y + paid p q x ≤ gap p x + paid x y z := by
  by_cases hx : x = 0
  · subst x
    have e : sub y (p ||| z) := by simpa [cover] using need_iff.mp a
    have hh : y ≠ 0 → y &&& q = 0 → y &&& z ≠ 0 := by
      intro hy hq
      obtain ⟨j,hj⟩ := witness hy
      rcases (hor ..).mp (subset.mp e j hj) with hp|hz
      · exact False.elim ((ne_of_has ((hand ..).mpr ⟨hj,subset.mp u j hp⟩)) hq)
      · exact ne_of_has ((hand ..).mpr ⟨hj,hz⟩)
    simp [gap,paid]
    split <;> split <;> grind
  · by_cases h : p=0 ∧ q &&& x ≠ 0
    · have hc := share (by rw [Nat.and_comm]; exact h.2 : x &&& q ≠ 0) (sub_self _) v
      simp [paid,gap,h.1,h.2,hx,hc]
    · have hh := fun he => share he u v
      rw [paid,if_neg h]
      unfold gap
      split <;> split <;> grind

variable {r p q : Nat} {xs ys : List Nat}

theorem Update.last (g : Update r p xs ys) (l : sub p q) :
    sub (back p xs) (back q ys) := by
  induction xs generalizing p q ys with
  | nil => cases ys <;> simp_all [Update, back]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ih (p:=x) (q:=y) (ys:=ys) g.2.2.2 g.2.1

theorem Update.tally (g : Update r p xs ys) (l : sub p q) :
    cuts q ys + paid p q (xs.headD r) ≤ cuts p xs + paid (back p xs) (back q ys) r := by
  induction xs generalizing p q ys with
  | nil => cases ys <;> simp_all [Update,cuts,back]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have h := charge l g.2.1 g.2.2.1
      have t := ih g.2.2.2 g.2.1
      rw [cuts,cuts,back,back,List.headD_cons]
      omega

theorem Update.sizes (g : Update r p xs ys) : ∀ y ∈ ys, y < 8 := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all [Update]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact g.1
      · exact ih g.2.2.2 z h

theorem Valid.grow (h : Valid xs) (g : Turn xs ys) : Valid ys := by
  have u := g.1
  cases xs with
  | nil => exact (h.1 rfl).elim
  | cons x xs =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have l := u.last (sub_self _)
      change sub (back x xs) (back y ys) at l
      have v := u.tally l
      simp only [back_cons,List.headD_cons] at v
      have t := h.2.2
      simp only [back_cons] at t
      refine ⟨?_,u.sizes,?_⟩
      · intro e
        exact h.1 (sub_zero (show sub x 0 from (show y=0 from e) ▸ u.2.1))
      · simp only [back_cons]
        omega

def Kernel (P : List Nat → Prop) : Prop :=
  ∀ xs, Valid xs → (P xs ↔ ¬ ∃ ys, Turn xs ys ∧ P ys)

theorem Kernel.correct {P : List Nat → Prop} (k : Kernel P) (a : Valid xs) :
    Loss xs ↔ P xs := by
  induction he : vacancies graph xs using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    have step {ys : List Nat} (g : Turn xs ys) : Loss ys ↔ P ys := by
      have lt := (smaller g.1).2 g.2
      rw [he] at lt
      exact ih _ lt (a.grow g) rfl
    rw [k xs a,Loss]
    constructor
    · rintro h ⟨ys,g,p⟩
      exact h _ g ((step g).mpr p)
    · intro h ys hm hp
      exact h ⟨ys,hm,(step hm).mp hp⟩

end Circular
