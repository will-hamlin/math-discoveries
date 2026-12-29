import Axes

/-! Compute order closures simultaneously for all pairs of label sets.
The first bit set includes the input and the second requires at least
one change. There is no cutoff on the size of a move. -/
namespace Rings.Packed

abbrev Dir := Nat → Bool
def Reach (u : Dir) (k x y : Nat) := ∀ j,
  x.testBit j = y.testBit j ∨ (j < k ∧ y.testBit j = u j)

theorem reach_zero (u : Dir) (x y : Nat) : Reach u 0 x y ↔ x = y := by
  constructor
  · exact fun h => Nat.eq_of_testBit_eq fun i =>
      (h i).resolve_right fun a => Nat.not_lt_zero _ a.1
  · rintro rfl
    exact fun _ => Or.inl rfl

theorem unchanged {u : Dir} {k x y : Nat} (h : Reach u k x y) :
    x.testBit k = y.testBit k := (h k).resolve_right fun a => Nat.lt_irrefl _ a.1

theorem changed {u : Dir} {k x y : Nat} (h : Reach u k x (flip y k)) : x ≠ y := by
  have e := unchanged h
  rw [flip_same] at e
  rintro rfl
  cases hp : x.testBit k <;> simp [hp] at e

theorem reach_step (u : Dir) (k x y : Nat) :
    Reach u (k+1) x y ↔
      Reach u k x y ∨ (y.testBit k = u k ∧ Reach u k x (flip y k)) := by
  constructor
  · intro h
    by_cases he : x.testBit k = y.testBit k
    · left
      intro j
      rcases h j with e | ⟨l,e⟩
      · exact Or.inl e
      · by_cases hj : j=k
        · subst j; exact Or.inl he
        exact Or.inr ⟨by omega,e⟩
    · refine Or.inr ⟨((h k).resolve_left he).2,?_⟩
      intro j
      by_cases hj : k=j
      · subst j
        left
        rw [flip_same]
        cases h₁ : x.testBit k <;> cases h₂ : y.testBit k <;> simp_all
      · rw [flip_other _ hj]
        exact (h j).imp_right fun a => ⟨by omega,a.2⟩
  · rintro (h | ⟨e,h⟩) j
    · exact (h j).imp_right fun a => ⟨by omega,a.2⟩
    · by_cases hj : k=j
      · subst j; exact Or.inr ⟨by omega,e⟩
      have t := h j
      rw [flip_other _ hj] at t
      exact t.imp_right fun a => ⟨by omega,a.2⟩

def saturate (w : Nat) (u : Dir) (f : Nat) : Nat → Nat × Nat
  | 0 => (f,0)
  | k+1 =>
    let a := saturate w u f k
    let b := push w k (u k) a.1
    (a.1 ||| b, a.2 ||| b)

def witness (w : Nat) (u : Dir) (f k y : Nat) (more : Prop) :=
  ∃ x, x < 2^w ∧ bit f x ∧ Reach u k x y ∧ (more → x ≠ y)

theorem saturate_iff (w : Nat) (u : Dir) (f k y : Nat) (l : k ≤ w) (hy : y < 2^w) :
    (bit (saturate w u f k).1 y ↔ witness w u f k y False) ∧
    (bit (saturate w u f k).2 y ↔ witness w u f k y True) := by
  induction k generalizing y with
  | zero => simp [saturate,witness,reach_zero,hy]
  | succ k ih =>
    have lk : k < w := l
    have ih' := ih y (Nat.le_of_lt lk) hy
    have ihf := (ih (flip y k) (Nat.le_of_lt lk) (flip_lt hy lk)).1
    have ext (more : Prop) : witness w u f (k+1) y more ↔
        witness w u f k y more ∨ (y.testBit k = u k ∧ witness w u f k (flip y k) False) := by
      constructor
      · rintro ⟨x,hx,b,r,n⟩
        rcases (reach_step ..).mp r with h | ⟨e,h⟩
        · exact Or.inl ⟨x,hx,b,h,n⟩
        · exact Or.inr ⟨e,x,hx,b,h,False.elim⟩
      · rintro (⟨x,hx,b,h,n⟩ | ⟨e,x,hx,b,h,_⟩)
        · exact ⟨x,hx,b,(reach_step ..).mpr (Or.inl h),n⟩
        · exact ⟨x,hx,b,(reach_step ..).mpr (Or.inr ⟨e,h⟩),fun _ => changed h⟩
    simp only [saturate,bor,push_iff lk,hy,true_and,ihf,ih'.1,ih'.2,ext]

theorem all_iff {w y : Nat} (hy : y < 2^w) (u : Dir) (f : Nat) :
    bit (saturate w u f w).1 y ↔ ∃ x, x < 2^w ∧ bit f x ∧ Reach u w x y := by
  simp only [(saturate_iff w u f w y (Nat.le_refl _) hy).1,witness,false_implies,and_true]

theorem strict_iff {w y : Nat} (hy : y < 2^w) (u : Dir) (f : Nat) :
    bit (saturate w u f w).2 y ↔ ∃ x, x < 2^w ∧ bit f x ∧ Reach u w x y ∧ x ≠ y := by
  simp only [(saturate_iff w u f w y (Nat.le_refl _) hy).2,witness,true_implies]

end Rings.Packed
