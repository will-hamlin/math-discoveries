import Cazenave.Encode
import Cazenave.Marked

/-! Interpreting a finite certificate on the original vertex set.
The integer loop sums both orientations at scale 1000, hence the factor 2000. -/
namespace RandicGap.Removal.Sieve
open SimpleGraph Finset Real DiameterGap DiameterQuestion
noncomputable section

theorem sums_eq (f : ℕ → ℕ) (n : ℕ) : sums f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sums]
  | succ n ih => rw [sums,ih,sum_range_succ]

private theorem val_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 5) (hb' : b ≤ 5) :
    (val (a*b):ℝ) ≤ 1000 * (1/√(a:ℝ) * (1/√(b:ℝ))) := by
  have ht : a*b ≤ 25 := Nat.mul_le_mul ha' hb'
  have hs : ((a*b:ℕ):ℝ) * (val (a*b):ℝ)^2 ≤ 1000000 := by exact_mod_cast val_sq ht
  have hp : 0 < √((a*b:ℕ):ℝ) := by positivity
  have hl : (val (a*b):ℝ) * √((a*b:ℕ):ℝ) ≤ 1000 := by
    have he : ((val (a*b):ℝ) * √((a*b:ℕ):ℝ))^2 ≤ 1000000 := by
      rw [mul_pow,sq_sqrt (by positivity),mul_comm]
      exact hs
    nlinarith only [he]
  have h := (le_div_iff₀ hp).mpr hl
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)] at h
  calc
    _ ≤ 1000 / (√(a:ℝ) * √(b:ℝ)) := h
    _ = _ := by simp [div_eq_mul_inv,mul_comm]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n k g : ℕ}
  {e : Fin n ≃ V}

theorem degree_eq (he : Represents G e k g) (i : Fin n) :
    degree n k g i = G.degree (e i) := by
  rw [degree,sums_eq,← G.card_neighborFinset_eq_degree,neighborFinset_eq_filter,
    card_filter,← e.sum_comp]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj (e i) (e j)
  · rw [(he i j).mpr h,if_pos h]; rfl
  · have hf := Bool.eq_false_iff.mpr (mt (he i j).mp h)
    rw [hf,if_neg h]; rfl

variable [DecidableEq V]

theorem low_le (he : Represents G e k g) (hp : ∀ v, 0 < G.degree v) (hn : n ≤ 6) :
    (low n k g:ℝ) ≤ 2000 * index G := by
  let f := weight G univ
  have hcard : Fintype.card V = n := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have hm (v : V) : G.degree v ≤ 5 := by have := G.degree_lt_card_verts v; omega
  rw [index_eq_randic,randic,show (2000:ℝ) * (form G univ f f / 2) = 1000 * form G univ f f by ring]
  rw [low,sums_eq,Nat.cast_sum,form,mul_sum,← e.sum_comp]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sums_eq,Nat.cast_sum,row,nbr,sum_filter,mul_sum,mul_sum,← e.sum_comp]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases h : G.Adj (e i) (e j)
  · rw [if_pos ((he i j).mpr h),if_pos h,degree_eq G he i,degree_eq G he j]
    simp only [f,weight,univ_degree]
    exact val_le (hp _) (hp _) (hm _) (hm _)
  · rw [if_neg (mt (he i j).mp h),if_neg h]
    simp

private def liftB (e : Fin n ≃ V) (m : ℕ → Bool) (v : V) := m (e.symm v)
private def liftW (e : Fin n ≃ V) (w : ℕ → ℕ) (v : V) := (w (e.symm v):ℝ)

private theorem row_eq (he : Represents G e k g) (m : ℕ → Bool) (w : ℕ → ℕ) (i : Fin n) :
    markedRow G (liftB e m) (liftW e w) (e i) =
      (sums (fun j => if i.val != j && (adj n k g i j != (m i && m j)) then w j else 0) n:ℝ) := by
  rw [markedRow,← e.sum_comp,sums_eq,Nat.cast_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have ha : decide (G.Adj (e i) (e j)) = adj n k g i j := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,he i j]
  simp [toggle,ha,liftB,liftW,Fin.ext_iff]

private theorem lift_lt (l s a u d : ℕ)
    (h : 4000000 * (u + s*a) < (l^2 + 4000000*d)*a) :
    (u:ℝ) < ((l:ℝ)^2/4000000 - (s:ℝ) + (d:ℝ)) * a := by
  have hr : 4000000 * ((u:ℝ) + s*a) < ((l:ℝ)^2 + 4000000*d)*a := by exact_mod_cast h
  linarith

variable [Nontrivial V]

theorem certificate (he : Represents G e k g) (hp : ∀ v, 0 < G.degree v)
    (hn : n ≤ 6) {m : ℕ → Bool} {w : ℕ → ℕ} (hb : better n k g m w = true) :
    (Fintype.card V:ℝ)-1 + second G < (index G)^2 := by
  have hw (v : V) : 0 < liftW e w v := by
    have h := every_spec.mp hb (e.symm v) (e.symm v).isLt
    rw [Bool.and_eq_true] at h
    unfold liftW
    exact_mod_cast (of_decide_eq_true h.1 : 0 < w (e.symm v))
  let B := (low n k g:ℝ)^2/4000000 - ((n-1:ℕ):ℝ)
  have hs : second G < B := by
    apply marked_strict G (liftB e m) (liftW e w) hw
    intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    have ht := every_spec.mp hb i i.isLt
    rw [Bool.and_eq_true] at ht
    rw [row_eq G he]
    simp only [liftB,liftW,e.symm_apply_apply]
    exact lift_lt _ _ _ _ _ (of_decide_eq_true ht.2)
  have hc : Fintype.card V = n := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have hp' : 1 ≤ n := hc ▸ (Fintype.card_pos (α:=V))
  unfold B at hs
  rw [Nat.cast_sub hp',Nat.cast_one] at hs
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) (low_le G he hp hn) 2
  rw [hc]
  linarith only [ht,hs]

#print axioms certificate

end
end RandicGap.Removal.Sieve
