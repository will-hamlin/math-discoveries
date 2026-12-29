import Cazenave.ChainGraph

/-! Weighted row sums, recording separately the contributions from block
vertices and additional vertices. -/
namespace RankBounds.Chain
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {s k t : ℕ} {a b : ℝ}

def weight (a b : ℝ) : Vertex s k t → ℝ
  | .inl _ => a
  | .inr (.inl _) => a
  | .inr (.inr _) => b

theorem positive (ha : 0 < a) (hb : 0 < b) (v : Vertex s k t) : 0 < weight a b v := by
  rcases v with _ | (_|_) <;> first | exact ha | exact hb

private theorem unique_sum {I J : Type} [Fintype I] [DecidableEq J] (f : I → J) (hf : Function.Injective f)
    (i : J) (hb : 0 ≤ b) : (∑ j, if i = f j then b else 0) ≤ b := by
  by_cases h : ∃ j, i = f j
  · obtain ⟨j,rfl⟩ := h
    simp [hf.eq_iff]
  · push Not at h
    simpa [h] using hb

private theorem one_extra (ht : t ≤ 1) (p : Prop) [Decidable p] (hb : 0 ≤ b) :
    (∑ _ : Fin t, if p then b else 0) ≤ b := by
  have h : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  by_cases g : p
  · simpa [g] using mul_le_of_le_one_left hb h
  · simpa [g] using hb

theorem from_x (ht : t ≤ 1) (i : Block s) (u : Fin k) (hb : 0 ≤ b) (a : ℝ) :
    ∑ v ∈ (graph s k t).neighborFinset (x i u), weight a b v ≤ (k:ℝ)*a + 2*b := by
  have first := unique_sum Fin.castSucc (Fin.castSucc_injective s) i hb
  have second := unique_sum Fin.succ (Fin.succ_injective s) i hb
  have more := one_extra ht (i = 0) hb
  have count : (∑ j : Fin s, if i = j.castSucc ∨ i = j.succ then b else 0) +
      (∑ _ : Fin t, if i = 0 then b else 0) ≤ 2*b := by
    by_cases h : i = 0
    · subst i
      simp only [Ne.symm (Fin.succ_ne_zero _),or_false,if_true] at more ⊢
      linarith only [first,more]
    · have z : (∑ j : Fin s, if i = j.castSucc ∨ i = j.succ then b else 0) ≤ b+b := by
        refine le_trans ?_ (add_le_add first second)
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _
        split_ifs <;> first | linarith | tauto
      simp only [h,if_false,sum_const_zero,add_zero]
      linarith
  rw [neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simpa [graph,edge,x,weight,sum_ite_irrel] using add_le_add_right count ((k:ℝ)*a)

theorem from_y (ht : t ≤ 1) (i : Block s) (u : Fin k) (hb : 0 ≤ b) (a : ℝ) :
    ∑ v ∈ (graph s k t).neighborFinset (y i u), weight a b v ≤ (k:ℝ)*a + 2*b := by
  have more := one_extra ht (i = 0) hb
  rw [neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h : (k:ℝ)*a + (∑ _ : Fin t, if i = 0 then b else 0) ≤ (k:ℝ)*a + 2*b := by linarith
  simpa [graph,edge,y,weight,sum_ite_irrel] using h

theorem from_z (ht : t ≤ 1) (j : Fin s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ v ∈ (graph s k t).neighborFinset (z j), weight a b v ≤ 2*(k:ℝ)*a + b := by
  have more := one_extra ht (j.castSucc = 0) hb
  have old : (∑ i : Block s, ∑ _ : Fin k, if i = j.castSucc ∨ i = j.succ then a else 0)
      ≤ 2*(k:ℝ)*a := by
    have bound (i : Block s) : (if i = j.castSucc ∨ i = j.succ then a else 0) ≤
        (if i = j.castSucc then a else 0) + if i = j.succ then a else 0 := by
      split_ifs <;> first | linarith | tauto
    refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun _ _ => bound i))) ?_
    simp [sum_add_distrib]
    linarith
  rw [neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simpa [graph,edge,z,weight,sum_ite_irrel] using add_le_add old more

theorem from_w (l : Fin t) (hb : 0 ≤ b) (a : ℝ) :
    ∑ v ∈ (graph s k t).neighborFinset (w l), weight a b v ≤ 2*(k:ℝ)*a + b := by
  have extra := unique_sum Fin.castSucc (Fin.castSucc_injective s) 0 hb
  rw [neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h : (k:ℝ)*a + ((k:ℝ)*a + ∑ j : Fin s, if 0 = j.castSucc then b else 0)
      ≤ 2*(k:ℝ)*a + b := by linarith
  simpa [graph,edge,w,weight,sum_ite_irrel,eq_comm] using h

end
end RankBounds.Chain
