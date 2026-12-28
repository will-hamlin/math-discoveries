import Cazenave.Algebra
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Graph and set conventions for the leaf induction

The vertex set is explicit throughout. Deletion means taking the induced graph
on a smaller finite subset, without relabeling the surviving vertices.
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

def nbr (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)
def deg (S : Finset V) (v : V) : ℝ := (nbr G S v).card
def weight (S : Finset V) (v : V) : ℝ := 1 / √(deg G S v)
def row (S : Finset V) (f : V → ℝ) (v : V) := ∑ w ∈ nbr G S v, f w
def form (S : Finset V) (f g : V → ℝ) := ∑ v ∈ S, f v * row G S g v
def randic (S : Finset V) := form G S (weight G S) (weight G S) / 2
def volume (S : Finset V) := ∑ v ∈ S, deg G S v

/-- Every nontrivial cut has an edge across it. -/
def Linked (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → T.Nonempty → T ≠ S →
    ∃ v ∈ T, ∃ w ∈ S, w ∉ T ∧ G.Adj v w

/-- No vertex is incident with every edge. -/
def Nonstar (S : Finset V) : Prop :=
  ∀ z ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ z ∧ w ≠ z ∧ G.Adj v w

variable {G} {S : Finset V} {v w : V}

@[simp] theorem mem_nbr : w ∈ nbr G S v ↔ w ∈ S ∧ G.Adj v w := mem_filter

theorem nbr_sub (G : SimpleGraph V) (S : Finset V) (v : V) : nbr G S v ⊆ S :=
  fun _ hw => (mem_nbr.mp hw).1

theorem nbr_sub_erase (G : SimpleGraph V) (S : Finset V) (v : V) :
    nbr G S v ⊆ S.erase v :=
  fun _ hw => mem_erase.mpr ⟨(mem_nbr.mp hw).2.ne.symm, (mem_nbr.mp hw).1⟩

theorem deg_le (hv : v ∈ S) : deg G S v ≤ (S.card : ℝ) - 1 := by
  have ht := card_le_card (nbr_sub_erase G S v)
  rw [card_erase_of_mem hv] at ht
  have hs := card_pos.mpr (show S.Nonempty from ⟨v, hv⟩)
  unfold deg
  rw [le_sub_iff_add_le]
  exact_mod_cast (show (nbr G S v).card + 1 ≤ S.card by omega)


theorem has_neighbor (hc : Linked G S) (hn : 2 ≤ S.card) (hv : v ∈ S) :
    (nbr G S v).Nonempty := by
  have hne : ({v} : Finset V) ≠ S := by
    intro eq
    rw [← eq, card_singleton] at hn
    omega
  obtain ⟨u, hu, w, hw, _, hadj⟩ := hc {v} (singleton_subset_iff.mpr hv)
    (singleton_nonempty v) hne
  rw [mem_singleton] at hu
  subst u
  exact ⟨w, mem_nbr.mpr ⟨hw, hadj⟩⟩

theorem deg_one_le (hc : Linked G S) (hn : 2 ≤ S.card) (hv : v ∈ S) :
    1 ≤ deg G S v := by
  have ht := card_pos.mpr (has_neighbor hc hn hv)
  unfold deg
  exact_mod_cast (show 1 ≤ (nbr G S v).card by omega)

theorem deg_two_le {u : V} (hw : w ∈ nbr G S v) (hu : u ∈ nbr G S v) (hne : w ≠ u) :
    2 ≤ deg G S v := by
  have ht := one_lt_card.mpr ⟨w, hw, u, hu, hne⟩
  unfold deg
  exact_mod_cast (show 2 ≤ (nbr G S v).card by omega)

theorem row_full (G : SimpleGraph V) (S : Finset V) (f : V → ℝ) (x : V) :
    row G S f x = ∑ y ∈ S, if G.Adj x y then f y else 0 := by
  unfold row nbr
  rw [sum_filter]

theorem form_symm (G : SimpleGraph V) (S : Finset V) (f g : V → ℝ) :
    form G S f g = form G S g f := by
  unfold form
  simp_rw [row_full, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.symm, mul_comm]
  · have hyx : ¬G.Adj y x := fun h => hxy h.symm
    simp [hxy, hyx]

theorem row_congr {f g : V → ℝ} (heq : ∀ u ∈ nbr G S v, f u = g u) :
    row G S f v = row G S g v :=
  sum_congr rfl heq

theorem form_change {f g : V → ℝ} (hv : v ∈ S) (heq : ∀ u ∈ S, u ≠ v → f u = g u)
    (w : V → ℝ) :
    form G S f w - form G S g w = (f v - g v) * row G S w v := by
  unfold form
  rw [← sum_sub_distrib, sum_eq_single_of_mem v hv, sub_mul]
  intro x hx hne
  rw [heq x hx hne, sub_self]

theorem form_change_both {f g : V → ℝ} (hv : v ∈ S)
    (heq : ∀ u ∈ S, u ≠ v → f u = g u) :
    form G S f f - form G S g g = 2 * (f v - g v) * row G S g v := by
  have hrow : row G S f v = row G S g v := row_congr fun u hu =>
    heq u (nbr_sub G S v hu) (mem_nbr.mp hu).2.ne.symm
  have h1 := form_change (G := G) hv heq f
  have h2 := form_change (G := G) hv heq g
  rw [hrow, form_symm G S g f] at h1
  linarith

theorem row_insert {a : V} (ha : a ∉ S) (f : V → ℝ) (x : V) :
    row G (insert a S) f x = (if G.Adj x a then f a else 0) + row G S f x := by
  rw [row_full, row_full, sum_insert ha]

theorem form_insert {a : V} (ha : a ∉ S) (f : V → ℝ) :
    form G (insert a S) f f = form G S f f + 2 * f a * row G S f a := by
  have hsum : (∑ x ∈ S, f x * (if G.Adj x a then f a else 0)) = f a * row G S f a := by
    rw [row_full, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hax : G.Adj a x
    · simp [hax, hax.symm, mul_comm]
    · have hxa : ¬ G.Adj x a := fun h => hax h.symm
      simp [hax, hxa]
  unfold form
  rw [sum_insert ha]
  simp_rw [row_insert ha, mul_add, sum_add_distrib]
  rw [hsum, if_neg G.irrefl]
  ring

end
end RandicGap
