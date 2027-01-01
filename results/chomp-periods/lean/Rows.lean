import Forever
import Opening
import Mathlib.Order.Interval.Finset.Nat

/-! From the legal moves of three-row Chomp to a stream at every permanent row.
All q here are middle-row arguments of f. A frozen row contributes offset zero. -/

namespace Chomp.Pulse
open Mex
open Finset
open scoped Classical
noncomputable section
variable {q r s b n t u v x p N : ℕ}

def offset (q r : ℕ) := f q r - q
def Live (r : ℕ) := ∀ q ≥ r, q < f q r
def Tail (n N p : ℕ) := ∀ r < n, ∀ q ≥ N, offset (q+p) r = offset q r
def booked (r q x : ℕ) := ∃ t < q, f t (min r t) = q+x

theorem ceiling (h : r ≤ q) : f q r ≤ q+r+1 := by
  let G := fun i => f i (min r i)
  have sub : Ico 1 (f q r) ⊆ (range q).image G ∪ (range r).image (f q) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    rw [mem_union]
    by_cases le : x ≤ r
    · rcases openings lo with ⟨s,a⟩ | ⟨t,e⟩
      · exact .inr (mem_image.mpr ⟨s,mem_range.mpr (lt_of_lt_of_le a.1 le), freeze a (by omega)⟩)
      have := diagonal_gt t
      exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),by
        unfold G; rw [Nat.min_eq_right (by omega : t ≤ r)];exact e⟩)
    rcases cover h (show r < x by omega) hi with ⟨t,lt,e⟩ | ⟨s,lt,e⟩
    · exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),e⟩)
    exact .inr (mem_image.mpr ⟨s,mem_range.mpr lt,e⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ico,card_range,card_range] at le
  omega

theorem start_bound (a : Start q r) : q ≤ 2*r := by
  obtain ⟨s,lt,e⟩ := propagation a le_rfl a.1
  have d := diagonal_strict lt
  have c := ceiling (show r ≤ r by omega)
  unfold D at d
  omega

theorem stale (h : ¬ Live r) : ∃ v ≤ 2*r, Start v r ∧ ∀ q ≥ 2*r+1, f q r = v ∧ offset q r = 0 := by
  unfold Live at h
  push Not at h
  obtain ⟨q,rq,le⟩ := h
  have a := frozen rq le
  have b := start_bound a
  refine ⟨_,b,a,?_⟩
  intro u hu
  have eq := freeze a (show f q r ≤ u by omega)
  exact ⟨eq, by unfold offset;omega⟩

theorem Tail.multiple (h : Tail n N p) (b : r < n) (l : N ≤ q) (j : ℕ) :
    offset (q+j*p) r = offset q r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h r b _ (by omega)]
    exact ih

theorem Tail.phase (h : Tail n N p) (b : r < n) (l : N ≤ s)
    (e : t % p = u % p) : offset (s+t) r = offset (s+u) r := by
  rcases le_total t u with le | le
  · obtain ⟨i,rfl⟩ := shift_by le e
    rw [← Nat.add_assoc]
    exact (h.multiple b (by omega) i).symm
  obtain ⟨i,rfl⟩ := shift_by le e.symm
  rw [← Nat.add_assoc]
  exact h.multiple b (by omega) i

theorem booked_bound (h : booked r q x) : x < r+1 := by
  obtain ⟨i,lt,e⟩ := h
  have := ceiling (min_le_right r i)
  omega

theorem booked_zero (h : Live r) (b : 2*r+1 ≤ q) : booked r q 0 := by
  rcases cover (show r ≤ q by omega) (show r < q by omega) (h q (by omega)) with
    ⟨i,lt,e⟩ | ⟨s,lt,e⟩
  · exact ⟨i,by omega,e⟩
  have := start_bound (show Start q s from ⟨by omega,e⟩)
  omega

theorem booked_vacant (h : Live r) (b : r ≤ q) : ¬ booked r q (offset q r) := by
  rintro ⟨i,lt,e⟩
  have u := h q b
  rw [offset,Nat.add_sub_of_le u.le] at e
  by_cases le : i ≤ r
  · rw [Nat.min_eq_right le] at e
    exact no_earlier_diagonal b rfl le lt e
  rw [Nat.min_eq_left (show r ≤ i by omega)] at e
  exact row_distinct (by omega) lt u.le rfl e

theorem booked_next (h : Live r) (b : r ≤ q) :
    booked r (q+1) x ↔ booked r q (x+1) ∨ x+1 = offset q r := by
  have := h q b
  unfold offset
  constructor
  · rintro ⟨i,lt,e⟩
    by_cases eq : i = q
    · subst i
      rw [Nat.min_eq_left b] at e
      exact .inr (by omega)
    exact .inl ⟨i,by omega,by omega⟩
  · rintro (⟨i,lt,e⟩ | e)
    · exact ⟨i,by omega,by omega⟩
    exact ⟨q,by omega,by rw [Nat.min_eq_left b];omega⟩

theorem booked_smaller (h : Live r) (l : 2*r+1 ≤ s) (tail : Tail r s p)
    (phase : t % p = u % p) (lt : offset (s+u) r < offset (s+t) r) :
    booked r (s+t) (offset (s+u) r) := by
  have a := h (s+u) (by omega)
  have b := h (s+t) (by omega)
  unfold offset at *
  rcases cover (show r ≤ s+t by omega) (show r < s+t+(f (s+u) r-(s+u)) by omega)
    (by omega) with ⟨i,hi,e⟩ | ⟨j,hj,e⟩
  · exact ⟨i,by omega,e⟩
  have eq := tail.phase hj le_rfl phase
  unfold offset at eq
  exact False.elim (column_distinct hj (by omega : r ≤ s+u) (by omega))

def row (h : Live r) (l : 2*r+1 ≤ s) (pos : 0 < p) (tail : Tail r s p) :
    Stream (r+1) p where
  bit t := booked r (s+t)
  pick t := offset (s+t) r
  period_pos := pos
  width_pos := Nat.succ_pos _
  cap t := by have := ceiling (show r ≤ s+t by omega); unfold offset;omega
  zero t := iff_of_true (booked_zero h (by omega))
    (by have := h (s+t) (by omega); unfold offset;omega)
  bound _ _ := booked_bound
  vacant _ := booked_vacant h (by omega)
  smaller _ _ := booked_smaller h l tail
  step t i := by rw [← Nat.add_assoc]; exact booked_next h (by omega)

end
end Chomp.Pulse
