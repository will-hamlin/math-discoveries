import Records

/-! Quantitative transfer between a source sequence and the hit counts.
The estimates hold on each finite prefix for every real slope above one. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section
variable {x y r s n : ℕ} {c E : ℝ}

def predicted (x : ℕ) : ℝ := 2*(A x : ℝ)-1-oldHits x

def rowsWithin (n : ℕ) (c E : ℝ) : Prop :=
  ∀ x ≤ n, ∀ r, Start x r → |(r : ℝ) - c * A x| ≤ E

def hitsWithin (n : ℕ) (c E : ℝ) : Prop :=
  ∀ x ≤ n, Outer x → |predicted x - c * A x| ≤ E

theorem predicted_eq (a : Start x r) :
    predicted x = (r : ℝ) + (larger x r).card := by
  have g : (r : ℝ) + oldHits x + (larger x r).card + 1 = 2*(A x : ℝ) := by
    exact_mod_cast balance a
  unfold predicted
  linarith

theorem from_rows (hc : 0 ≤ c) (b : rowsWithin n c E) : hitsWithin n c E := by
  rintro x le ⟨r,a⟩
  have this := (abs_le.mp (b x le r a))
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [predicted_eq a]
    linarith [Nat.cast_nonneg (α := ℝ) (larger x r).card]
  let k := ((range (x+1)).filter (fun y => Outer y)).sup sourceOf
  have up : ∀ y ≤ x, ∀ s, Start y s → s ≤ k := by
    intro y h s e
    rw [← of_start e]
    exact le_sup (f := sourceOf) (mem_filter.mpr ⟨mem_range.mpr (by omega),⟨s,e⟩⟩)
  have l : (k : ℝ) ≤ c * A x + E := by
    have ne : ((range (x+1)).filter (fun y => Outer y)).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨r,a⟩⟩⟩
    obtain ⟨y,hy,m⟩ := exists_max_image _ sourceOf ne
    have g : k ≤ sourceOf y := Finset.sup_le m
    obtain ⟨yy,w⟩ := mem_filter.mp hy
    have xy : y ≤ x := by have := mem_range.mp yy;omega
    have lo := (abs_le.mp (b y (xy.trans le) _ (of_outer w))).2
    have ma := mul_le_mul_of_nonneg_left (show (A y : ℝ) ≤ A x from
      by exact_mod_cast A_mono xy) hc
    linarith [show (k : ℝ) ≤ sourceOf y by exact_mod_cast g]
  have g : 2*(A x : ℝ) ≤ k + (oldHits x : ℝ) + 1 := by
    exact_mod_cast (record_test x k).mp up x le_rfl ⟨r,a⟩
  unfold predicted
  linarith

theorem inversion_error (hc : 1 < c) (he : 0 ≤ E) (b : hitsWithin n c E)
    (le : x ≤ n) (a : Start x r) :
    ((larger x r).card : ℝ) ≤ 2*E/(c-1) := by
  have pos : 0 < c-1 := by linarith
  refine (le_div_iff₀ pos).mpr ?_
  by_cases z : (larger x r).Nonempty
  · obtain ⟨y,l,s,_,g,u,v⟩ := distant_inversion a z
    have f := (abs_le.mp (b x le ⟨r,a⟩)).1
    have d := (abs_le.mp (b y (l.le.trans le) ⟨s,g⟩)).2
    have uu : (A y : ℝ) + (larger x r).card ≤ A x := by exact_mod_cast u
    have vv : (A x : ℝ) + oldHits y < (A y : ℝ) + oldHits x := by exact_mod_cast v
    have m := mul_le_mul_of_nonneg_right uu pos.le
    unfold predicted at f d
    linarith
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,Nat.cast_zero,zero_mul]
  linarith

theorem from_hits (hc : 1 < c) (he : 0 ≤ E) (b : hitsWithin n c E) :
    rowsWithin n c (E + 2*E/(c-1)) := by
  intro x le r a
  have u := abs_le.mp (b x le ⟨r,a⟩)
  have v := inversion_error hc he b le a
  have z : (0:ℝ) ≤ (larger x r).card := Nat.cast_nonneg _
  rw [predicted_eq a] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Chomp.Scale
