import Cazenave.ChainSums

/-! Lower-bound the index using just the complete bipartite edges. -/
namespace RankBounds.Chain
open SimpleGraph Finset DiameterQuestion Real
open scoped Classical
noncomputable section

variable {s k t : ℕ}

theorem old_degree (ht : t ≤ 1) (i : Block s) (a : Fin k) :
    (graph s k t).degree (x i a) ≤ k+2 ∧ (graph s k t).degree (y i a) ≤ k+2 := by
  have constant : (weight 1 1 : Vertex s k t → ℝ) = fun _ => 1 := by
    funext v
    rcases v with _ | (_|_) <;> rfl
  have h := from_x ht i a (by norm_num : (0:ℝ) ≤ 1) 1
  have g := from_y ht i a (by norm_num : (0:ℝ) ≤ 1) 1
  simp [constant] at h g
  exact_mod_cast And.intro h g

private def oldEdge (p : Block s × Fin k × Fin k) : Sym2 (Vertex s k t) :=
  s(x p.1 p.2.1, y p.1 p.2.2)

private theorem old_injective : Function.Injective (oldEdge (s:=s) (k:=k) (t:=t)) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩
  simp [oldEdge,x,y]
  grind

/-- Count only the original complete bipartite edges. -/
theorem index_lower (ht : t ≤ 1) (hk : 0 < k) :
    ((s:ℝ)+1) * k^2 / (k+2:ℝ) ≤ index (graph s k t) := by
  let F := contribution (graph s k t)
  let T := (univ : Finset (Block s × Fin k × Fin k)).image (oldEdge (t:=t))
  have keep : T ⊆ (graph s k t).edgeFinset := by
    intro e he
    obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset]
    change (graph s k t).Adj (x i a) (y i b)
    simp [graph,edge,x,y]
  have pos (e : Sym2 (Vertex s k t)) : 0 ≤ F e := by
    induction e using Sym2.ind with
    | _ u v =>
      change 0 ≤ 1 / √(((graph s k t).degree u:ℝ) * (graph s k t).degree v)
      positivity
  have each (e : Sym2 (Vertex s k t)) (he : e ∈ T) : 1/(k+2:ℝ) ≤ F e := by
    obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp he
    have ha : (graph s k t).Adj (x i a) (y i b) := by simp [graph,edge,x,y]
    have hx := ha.degree_pos_left
    have hy := ha.degree_pos_right
    change 1 / (k+2:ℝ) ≤ 1 / √(((graph s k t).degree (x i a):ℝ) * (graph s k t).degree (y i b))
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast (old_degree ht i a).1)
      (by exact_mod_cast (old_degree ht i b).2) (by positivity) (by positivity)
  calc
    _ = ∑ _ ∈ T, 1/(k+2:ℝ) := by
      rw [sum_const,nsmul_eq_mul,show T.card = (s+1)*(k*k) by
        simp [T,card_image_of_injective _ old_injective,Block]]
      push_cast
      ring
    _ ≤ ∑ e ∈ T, F e := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg keep (fun e _ _ => pos e)

theorem index_estimate (ht : t ≤ 1) (hk : 0 < k) :
    ((s:ℝ)+1) * (k-2:ℝ) ≤ index (graph s k t) := by
  apply le_trans _ (index_lower ht hk)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [(show 0 ≤ (s:ℝ) by positivity)]

end
end RankBounds.Chain
