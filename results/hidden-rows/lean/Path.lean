import Ranks

/-! Stop the diagonal at height n and continue along row n. All bounds below include q=n. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {j k n p q r t : ℕ}

/-- History down the diagonal, then along the row being queried. -/
def traceAt (n j : ℕ) := f j (min n j)
def pastSet (n q : ℕ) := (range q).image (traceAt n)
def prefixSet (n q : ℕ) := (range n).image (f q)
def doubleUse (n q : ℕ) := pastSet n q ∩ prefixSet n q
def loss (n q : ℕ) := q+n+1-f q n

theorem column_one {S : Finset ℕ} (sub : S ⊆ range q) :
    Set.InjOn (f q) ↑S := by
  intro r hr s hs e
  exact column_injective (mem_range.mp (sub hr)).le (mem_range.mp (sub hs)).le e

theorem on_diag (h : j ≤ n) : traceAt n j = D j := by
  rw [traceAt,Nat.min_eq_right h,D]

theorem trace_above (n j : ℕ) : min n j < traceAt n j :=
  lower (min_le_right n j)

theorem trace_live (_nq : n ≤ q) (live : q < f q n) (jq : j < q) :
    j < traceAt n j := by
  by_cases small : j ≤ n
  · rw [on_diag small]
    exact diagonal_gt j
  rw [traceAt,Nat.min_eq_left (show n ≤ j by omega)]
  by_contra bad
  have e := freeze (frozen (show n ≤ j by omega) (by omega : f j n ≤ j))
    (show f j n ≤ q by omega)
  omega

theorem trace_ne (nq : n ≤ q) (live : q < f q n) (kj : k < j) (jq : j < q) :
    traceAt n k ≠ traceAt n j := by
  by_cases kn : k ≤ n
  · rw [on_diag kn]
    exact no_earlier_diagonal (min_le_right n j) rfl (show k ≤ min n j by omega) kj
  have b := trace_live nq live jq
  simp only [traceAt,Nat.min_eq_left (show n ≤ k by omega),
    Nat.min_eq_left (show n ≤ j by omega)] at b ⊢
  exact row_distinct (by omega) kj b.le rfl

theorem trace_one {S : Finset ℕ} (nq : n ≤ q) (live : q < f q n) (sub : S ⊆ range q) :
    Set.InjOn (traceAt n) ↑S := by
  intro j hj k hk e
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (trace_ne nq live h (mem_range.mp (sub hk)) e)
  · exact h
  exact False.elim (trace_ne nq live h (mem_range.mp (sub hj)) e.symm)

/-- Coverage holds already at every prefix of the history. -/
theorem trace_fill (pos : 0 < p) (lt : p < traceAt n j) :
    p ∈ pastSet n j ∪ prefixSet (min n j) j := by
  rw [mem_union]
  by_cases small : p ≤ min n j
  · rcases openings pos with ⟨r,a⟩ | ⟨t,e⟩
    · exact .inr (mem_image.mpr ⟨r,mem_range.mpr (lt_of_lt_of_le a.1 small),
        freeze a (by omega)⟩)
    · have := diagonal_gt t
      exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),
        (on_diag (by omega : t ≤ n)).trans e⟩)
  rcases cover (min_le_right n j) (show min n j < p by omega) lt
    with ⟨t,tl,e⟩ | ⟨r,rl,e⟩
  · rw [show min (min n j) t = min n t by omega] at e
    exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),e⟩)
  · exact .inr (mem_image.mpr ⟨r,mem_range.mpr rl,e⟩)

theorem cover_low (nq : n ≤ q) (live : q < f q n) :
    Ico 1 (q+1) ⊆ pastSet n q ∪ prefixSet n q := by
  intro p hp
  obtain ⟨pos,le⟩ := mem_Ico.mp hp
  have h : p < traceAt n q := by rw [traceAt,Nat.min_eq_left nq]; omega
  simpa only [Nat.min_eq_left nq] using trace_fill pos h

theorem double_bound (nq : n ≤ q) :
    (doubleUse n q).card ≤ loss n q := by
  have h : Ico 1 (f q n) ⊆ pastSet n q ∪ prefixSet n q := by
    intro p hp
    obtain ⟨pos,lt⟩ := mem_Ico.mp hp
    have h : p < traceAt n q := by rwa [traceAt,Nat.min_eq_left nq]
    simpa only [Nat.min_eq_left nq] using trace_fill pos h
  have u := card_le_card h
  rw [Nat.card_Ico] at u
  have v := card_union_add_card_inter (pastSet n q) (prefixSet n q)
  have a : (pastSet n q).card ≤ q := card_image_le.trans (le_of_eq (card_range _))
  have b : (prefixSet n q).card ≤ n := card_image_le.trans (le_of_eq (card_range _))
  unfold doubleUse loss
  omega

theorem double_large (nq : n ≤ q) (live : q < f q n) (h : p ∈ doubleUse n q) : q < p := by
  obtain ⟨a,b⟩ := mem_inter.mp h
  obtain ⟨i,hi,e⟩ := mem_image.mp a
  obtain ⟨r,hr,rfl⟩ := mem_image.mp b
  have iq := mem_range.mp hi
  have rn := mem_range.mp hr
  by_contra bad
  have fr := frozen (show r ≤ q by omega) (by omega : f q r ≤ q)
  by_cases small : i ≤ n
  · rw [on_diag small] at e
    exact exclusive ⟨r,fr⟩ ⟨i,e⟩
  have b := trace_live nq live iq
  rw [traceAt,Nat.min_eq_left (show n ≤ i by omega)] at e b
  have := host_lt fr (show n ≤ i by omega) (by omega) e
  omega

/-- At most n terms in the two error sums are nonzero, in total. -/
theorem complementary (nq : n ≤ q) (live : q < f q n) :
    ((range q).filter (fun j => q < traceAt n j)).card +
    ((range n).filter (fun r => q < f q r)).card ≤ n := by
  let X := (range q).filter (fun j => ¬q < traceAt n j)
  let Y := (range n).filter (fun r => ¬q < f q r)
  have sub : Ico 1 (q+1) ⊆ X.image (traceAt n) ∪ Y.image (f q) := by
    intro p hp
    have := (mem_Ico.mp hp).2
    rw [mem_union]
    rcases mem_union.mp (cover_low nq live hp) with l | l
    · obtain ⟨i,hi,e⟩ := mem_image.mp l
      exact .inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,e⟩)
    · obtain ⟨i,hi,e⟩ := mem_image.mp l
      exact .inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,e⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ico] at le
  have u : ((range q).filter (fun j => q < traceAt n j)).card + X.card = q :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  have v : ((range n).filter (fun r => q < f q r)).card + Y.card = n :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  omega

end
end Chomp.Scale
