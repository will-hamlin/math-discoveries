import Cazenave.RemovalAlgebra
import Cazenave.RemovalEnergy

/-! Sum endpoint charges in the graph remaining after deleting z. -/
namespace RandicGap.Removal
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} (G : SimpleGraph V) (S : Finset V) (z : V) (D : ℝ)

structure Pivot : Prop where
  fresh : z ∉ S
  value : deg G S z = D^2
  large : 2 ≤ D
  pos : ∀ v ∈ S, 1 ≤ deg G (insert z S) v
  upper : ∀ v ∈ S, deg G (insert z S) v ≤ D^2

def root (v : V) := √(deg G (insert z S) v)
def cap (v : V) := min D (√(deg G S v + 1))
def levy (v : V) := tax (root G S z v) (cap G S D v)
def income (v : V) :=
  (if G.Adj z v then 2/root G S z v else 0) + 2 * deg G S v * levy G S z D v

variable {G S z D} {v u : V}

theorem bump (hz : z ∉ S) (v : V) :
    deg G (insert z S) v = (if G.Adj z v then 1 else 0) + deg G S v := by
  have hf (A : Finset V) : row G A (fun _ ↦ 1) v = deg G A v := by simp [row,deg]
  rw [← hf,← hf,row_insert hz]
  rw [show G.Adj v z = G.Adj z v from propext (G.adj_comm v z)]

namespace Pivot

variable (p : Pivot G S z D)
include p

theorem root_one (hv : v ∈ S) : 1 ≤ root G S z v := by
  simpa [root] using Real.sqrt_le_sqrt (p.pos v hv)

theorem root_le (hv : v ∈ S) : root G S z v ≤ cap G S D v := by
  have hp : 0 ≤ D := by linarith [p.large]
  apply le_min
  · simpa [root,Real.sqrt_sq hp] using Real.sqrt_le_sqrt (p.upper v hv)
  · apply Real.sqrt_le_sqrt
    rw [bump p.fresh]
    split <;> linarith

theorem cap_two (hv : v ∈ active G S) : √2 ≤ cap G S D v := by
  apply le_min
  · exact le_trans (by norm_num : √(2:ℝ) ≤ 2) p.large
  · exact Real.sqrt_le_sqrt (by linarith [count_one hv])

theorem pay (hv : v ∈ S) :
    (1 + if G.Adj z v then 1 else 0) ≤ income G S z D v ∧
    (¬ G.Adj z v → 1 + (if G.Adj z v then 1 else 0) < income G S z D v) := by
  have hx := root_one p hv
  have he : (root G S z v)^2 = deg G (insert z S) v := Real.sq_sqrt (by linarith [p.pos v hv])
  rw [bump p.fresh] at he
  by_cases ha : G.Adj z v
  · have ha' : root G S z v = cap G S D v := by
      apply le_antisymm (root_le p hv)
      apply le_trans (min_le_right _ _)
      rw [root,bump p.fresh,if_pos ha,add_comm]
    rw [if_pos ha] at he
    constructor
    · rw [income,if_pos ha,if_pos ha,levy,← ha']
      have ht := neighbor_tax (show 0 < root G S z v by linarith)
      rw [he] at ht
      linarith only [ht]
    · exact fun h ↦ (h ha).elim
  · rw [if_neg ha,zero_add] at he
    have hgt : 1 < cap G S D v := by
      have hv' : v ∈ active G S := mem_active.mpr ⟨hv,by nlinarith⟩
      exact lt_of_lt_of_le (by rw [Real.lt_sqrt (by norm_num)]; norm_num : (1:ℝ)<√2) (cap_two p hv')
    have ht := outside_tax hx (root_le p hv) hgt
    rw [he] at ht
    simp only [income,levy,if_neg ha,zero_add,add_zero]
    exact ⟨ht.le,fun _ ↦ ht⟩

theorem receipts :
    (S.card:ℝ)+D^2 ≤ ∑ v ∈ S, income G S z D v ∧
    (D^2 < S.card → (S.card:ℝ)+D^2 < ∑ v ∈ S, income G S z D v) := by
  have he : (S.card:ℝ) + D^2 = ∑ v ∈ S, (1 + if G.Adj z v then (1:ℝ) else 0) := by
    rw [← p.value,sum_add_distrib,← sum_filter]
    simp [deg,nbr]
  rw [he]
  have hle := fun v hv ↦ (p.pay (v:=v) hv).1
  refine ⟨sum_le_sum hle,fun hlt ↦ sum_lt_sum hle ?_⟩
  have hn : (nbr G S z).card < S.card := by
    rw [← p.value,deg] at hlt
    exact_mod_cast hlt
  obtain ⟨v,hv,hnv⟩ := exists_mem_notMem_of_card_lt_card hn
  exact ⟨v,hv,(p.pay hv).2 (fun ha ↦ hnv (mem_nbr.mpr ⟨hv,ha⟩))⟩

theorem account :
    2 * (∑ v ∈ S, deg G S v * levy G S z D v) + coeff D * total G S ≤
    D * form G S (weight G (insert z S)) (weight G (insert z S)) := by
  let one : V → ℝ := fun _ ↦ 1
  let f := levy G S z D
  have hrow : ∑ v ∈ S, deg G S v * f v = form G S f one := by
    refine sum_congr rfl fun v _ ↦ ?_
    simp [row,deg,one,mul_comm]
  change 2 * (∑ v ∈ S, deg G S v * f v) + _ ≤ _
  rw [hrow,two_mul,form_symm G S f one]
  conv_lhs => lhs; rhs; rw [form_symm G S one f]
  unfold total form
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  simp only [row,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun w hw ↦ ?_
  have hw' := (mem_erase.mp (neighbors hv hw)).2
  have hws := (mem_active.mp hw').1
  simp only [one,one_mul,mul_one,f]
  rw [add_comm (levy G S z D w)]
  exact edge p.large (by linarith [p.root_one hv]) (by linarith [p.root_one hws])
    (p.root_le hv) (p.root_le hws) (p.cap_two (incident hw hv)) (min_le_left _ _)
    (p.cap_two hw') (min_le_left _ _) (min_le_right _ _) (min_le_right _ _)

theorem combine :
    (∑ v ∈ S, income G S z D v) + coeff D * total G S ≤
      2 * D * randic G (insert z S) := by
  let f := weight G (insert z S)
  have hp : 0 < D := by linarith [p.large]
  have hz : f z = 1/D := by
    have he : deg G (insert z S) z = D^2 := by
      rw [bump p.fresh, if_neg G.irrefl, zero_add, p.value]
    simp only [f,weight,he,Real.sqrt_sq hp.le]
  have h1 : ∑ v ∈ S, (if G.Adj z v then 2/root G S z v else 0) =
      2 * row G S f z := by
    rw [row, nbr,← sum_filter,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [f,weight,root,div_eq_mul_inv]
  have h2 : ∑ v ∈ S, 2 * deg G S v * levy G S z D v =
      2 * ∑ v ∈ S, deg G S v * levy G S z D v := by simp only [mul_sum,mul_assoc]
  have h3 : 2 * D * randic G (insert z S) = D * form G S f f + 2 * row G S f z := by
    change 2 * D * (form G (insert z S) f f / 2) = _
    rw [form_insert p.fresh,hz]
    field_simp
  rw [h3]
  simp only [income,sum_add_distrib,h1,h2]
  unfold f
  linarith only [p.account]

theorem removal (hs : 6 ≤ (S.card:ℝ)) (h : 0 < volume G S) :
    (S.card:ℝ) + √(budget G S) < (randic G (insert z S))^2 := by
  have hD : D^2 ≤ S.card := by
    rw [← p.value,deg]
    exact_mod_cast card_le_card (nbr_sub G S z)
  have ht := total_lower h
  have hc := mul_le_mul_of_nonneg_left ht (coeff_pos p.large).le
  refine finish p.large hs hD (Real.sqrt_pos.mpr (budget_pos G S)) ?_ ?_
  · linarith only [hc,p.receipts.1,p.combine]
  · intro hlt
    linarith only [hc,p.receipts.2 hlt,p.combine]

#print axioms removal

end Pivot
end
end RandicGap.Removal
