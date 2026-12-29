import Cazenave.HubGraph

namespace RankBounds
open SimpleGraph Finset DiameterQuestion Real
open scoped Classical
noncomputable section

variable {s k : ℕ}

private theorem cover {I : Type} [Fintype I] (v : Vtx s k)
    (f : Vtx s k → ℝ) (hf : ∀ u, 0 ≤ f u)
    (g : I → Vtx s k) (inj : Function.Injective g)
    (h : ∀ u, (hub s k).Adj v u → ∃ i, g i = u) :
    ∑ u ∈ (hub s k).neighborFinset v, f u ≤ ∑ i, f (g i) := by
  have sub : (hub s k).neighborFinset v ⊆ univ.image g := by
    intro u hu
    obtain ⟨i,rfl⟩ := h u (by simpa only [SimpleGraph.mem_neighborFinset] using hu)
    exact mem_image_of_mem g (mem_univ i)
  rw [← sum_image (f:=f) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => hf u)

theorem x_cover (i : Block s) (a : Fin k) (f : Vtx s k → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ (hub s k).neighborFinset (x i a), f u ≤
      (∑ b : Fin k, f (y i b)) + ∑ j : Fin s, f (z j) := by
  let g : Fin k ⊕ Fin s → Vtx s k := Sum.elim (y i) z
  have inj : Function.Injective g := by
    rintro (b|j) (c|l) <;> simp [g,y,z]
  have sub : ∀ u, (hub s k).Adj (x i a) u → ∃ t, g t = u := by
    rintro (⟨j,b⟩ | (⟨j,b⟩ | j)) h <;> simp [hub,x,left,right] at h
    · exact ⟨.inl b, by simp [g,y,h]⟩
    · exact ⟨.inr j, rfl⟩
  simpa [g,Fintype.sum_sum_type] using cover (x i a) f hf g inj sub

theorem y_cover (i : Block s) (a : Fin k) (f : Vtx s k → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ (hub s k).neighborFinset (y i a), f u ≤ ∑ b : Fin k, f (x i b) := by
  apply cover _ _ hf (x i) (by intro b c; simp [x])
  rintro (⟨j,b⟩ | (⟨j,b⟩ | j)) h <;> simp [hub,y,left,right] at h
  exact ⟨b, by simp [x,h]⟩

theorem z_cover (j : Fin s) (f : Vtx s k → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ (hub s k).neighborFinset (z j), f u ≤
      (∑ b : Fin k, f (x none b)) + ∑ b : Fin k, f (x (some j) b) := by
  let g : Fin k ⊕ Fin k → Vtx s k := Sum.elim (x none) (x (some j))
  have inj : Function.Injective g := by
    rintro (b|b) (c|c) <;> simp [g,x]
  have sub : ∀ u, (hub s k).Adj (z j) u → ∃ t, g t = u := by
    rintro (⟨i,b⟩ | (⟨i,b⟩ | l)) h <;> simp [hub,z,left,right] at h
    rcases h with rfl|rfl
    · exact ⟨.inl b,rfl⟩
    · exact ⟨.inr b,rfl⟩
  simpa [g,Fintype.sum_sum_type] using cover (z j) f hf g inj sub

theorem dx (i : Block s) (a : Fin k) : (hub s k).degree (x i a) ≤ k+s := by
  have h := x_cover i a (fun _ => (1:ℝ)) (by simp)
  simp at h
  exact_mod_cast h

theorem dy (i : Block s) (a : Fin k) : (hub s k).degree (y i a) ≤ k := by
  simpa using y_cover i a (fun _ => (1:ℝ)) (by simp)

theorem degree_bound (hs : s ≤ k) : (hub s k).maxDegree ≤ 2*k := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  rintro (⟨i,a⟩ | (⟨i,a⟩ | j))
  · exact (dx i a).trans (by omega)
  · exact (dy i a).trans (by omega)
  · rw [two_mul]
    have h := z_cover j (k:=k) (fun _ => (1:ℝ)) (by simp)
    simp at h
    exact_mod_cast h

end
end RankBounds
