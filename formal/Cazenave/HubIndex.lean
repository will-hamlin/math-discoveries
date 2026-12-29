import Cazenave.HubSums

namespace RankBounds
open SimpleGraph Finset DiameterQuestion Real
open scoped Classical
noncomputable section

variable {s k : ℕ}

private def oldEdge (p : Block s × Fin k × Fin k) : Sym2 (Vtx s k) :=
  s(x p.1 p.2.1, y p.1 p.2.2)

private theorem old_injective : Function.Injective (oldEdge (s:=s) (k:=k)) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩
  simp [oldEdge,x,y]
  grind

/-- Count only the original complete bipartite edges. -/
theorem index_lower (hk : 0 < k) :
    ((s:ℝ)+1) * k^2 / (k+s:ℝ) ≤ index (hub s k) := by
  let F := contribution (hub s k)
  let T := (univ : Finset (Block s × Fin k × Fin k)).image oldEdge
  have keep : T ⊆ (hub s k).edgeFinset := by
    intro e he
    obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset]
    change (hub s k).Adj (x i a) (y i b)
    simp [hub,x,y,left,right]
  have pos (e : Sym2 (Vtx s k)) : 0 ≤ F e := by
    induction e using Sym2.ind with
    | _ u v =>
      change 0 ≤ 1 / √(((hub s k).degree u:ℝ) * (hub s k).degree v)
      positivity
  have each (e : Sym2 (Vtx s k)) (he : e ∈ T) : 1/(k+s:ℝ) ≤ F e := by
    obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp he
    have ha : (hub s k).Adj (x i a) (y i b) := by simp [hub,x,y,left,right]
    have hx := ha.degree_pos_left
    have hy := ha.degree_pos_right
    change 1 / (k+s:ℝ) ≤ 1 / √(((hub s k).degree (x i a):ℝ) * (hub s k).degree (y i b))
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast dx i a)
      (by exact_mod_cast (dy i b).trans (Nat.le_add_right k s)) (by positivity) (by positivity)
  calc
    _ = ∑ _ ∈ T, 1/(k+s:ℝ) := by
      rw [sum_const,nsmul_eq_mul,show T.card = (s+1)*(k*k) by
        simp [T,card_image_of_injective _ old_injective,Block]]
      push_cast
      ring
    _ ≤ ∑ e ∈ T, F e := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg keep (fun e _ _ => pos e)

end
end RankBounds
