import Zykov.Basic

/-! Integer transportation by removing one unit of capacity and uncrossing tight cuts. -/
namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def cuts (C : Mat V) (r s : V → ℤ) : Prop :=
  ∀ S T : Finset V, (∑ i ∈ S, r i) - (∑ i ∈ T, s i) ≤ box C S Tᶜ

def transports (C : Mat V) (r s : V → ℤ) : Prop :=
  ∃ A : Mat V, (∀ i j, 0 ≤ A i j ∧ A i j ≤ C i j) ∧
    (∀ i, row A i = r i) ∧ (∀ j, (∑ i, A i j) = s j)

lemma boxIte (C : Mat V) (S T : Finset V) :
    box C S Tᶜ = ∑ i, ∑ j, if i ∈ S ∧ j ∉ T then C i j else 0 := by
  rw [box, ← univ_inter S, ← sum_ite_mem]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    rw [← univ_inter Tᶜ, ← sum_ite_mem]
    simp [hi]
  · simp [hi]

lemma box_submod {C : Mat V} (hC : nonnegative C) (S T U W : Finset V) :
    box C (S ∪ U) (T ∪ W)ᶜ + box C (S ∩ U) (T ∩ W)ᶜ ≤
    box C S Tᶜ + box C U Wᶜ := by
  simp only [boxIte, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := hC i j
  by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ U <;>
    by_cases h₃ : j ∈ T <;> by_cases h₄ : j ∈ W <;> simp [h₁,h₂,h₃,h₄,h]

lemma take_unit {C : Mat V} {r s : V → ℤ} (hc : cuts C r s) (u v : V)
    (hC : nonnegative (fun i j => C i j - arc u v i j)) :
    cuts (fun i j => C i j - arc u v i j) r s ∨
    cuts (fun i j => C i j - arc u v i j)
      (fun i => r i - unitAt u i) (fun j => s j - unitAt v j) := by
  by_cases h : cuts (fun i j => C i j - arc u v i j) r s
  · exact Or.inl h
  right
  unfold cuts at h
  push Not at h
  obtain ⟨S,T,bad⟩ := h
  have hst := hc S T
  simp only [box_sub, box_arc, mem_compl] at bad
  have hu : u ∈ S := by by_contra hh; simp [hh] at bad; omega
  have hv : v ∉ T := by intro hh; simp [hh] at bad; omega
  simp [hu,hv] at bad
  intro U W
  have huw := hc U W
  rw [box_sub, box_arc]
  simp only [Finset.sum_sub_distrib, unitAt, sum_ite_eq', mem_compl]
  by_cases h₁ : u ∈ U
  · by_cases h₂ : v ∈ W <;> simp [h₁,h₂] <;> omega
  by_cases h₂ : v ∈ W
  · simp only [h₁,h₂,if_true,if_false,not_true_eq_false]
    have sub := box_submod hC S T U W
    simp only [box_sub, box_arc, mem_union, mem_inter, mem_compl, hu,hv,h₁,h₂] at sub
    simp at sub
    have un := hc (S ∪ U) (T ∪ W)
    have it := hc (S ∩ U) (T ∩ W)
    simp only [compl_union,compl_inter] at un it
    have sr := sum_union_inter (s₁:=S) (s₂:=U) (f:=r)
    have ss := sum_union_inter (s₁:=T) (s₂:=W) (f:=s)
    omega
  · simp [h₁,h₂]; omega

theorem transport {C : Mat V} {r s : V → ℤ} (hC : nonnegative C)
    (he : ∑ i, r i = ∑ i, s i) (hc : cuts C r s) : transports C r s := by
  by_cases h : ∃ u v, 0 < C u v
  · obtain ⟨u,v,hpos⟩ := h
    let D : Mat V := fun i j => C i j - arc u v i j
    have hD : nonnegative D := by
      intro i j
      by_cases hi : i = u <;> by_cases hj : j = v
      · subst i; subst j; simp [D, arc, unitAt]; omega
      all_goals simp [D,arc,unitAt,hi,hj] ; apply hC
    have dec : (total D).toNat < (total C).toNat := by
      have hn : 0 ≤ total D := sum_nonneg fun i _ => sum_nonneg fun j _ => hD i j
      have ht : total D = total C - 1 := by
        unfold D
        rw [total_sub]
        simp [total]
      omega
    rcases take_unit hc u v hD with keep | take
    · obtain ⟨A,ha,hr,hs⟩ := transport hD he keep
      refine ⟨A,fun i j => ⟨(ha i j).1, (ha i j).2.trans ?_⟩,hr,hs⟩
      exact sub_le_self _ (by unfold arc unitAt; split <;> split <;> simp)
    · have he' : (∑ i, (r i - unitAt u i)) = ∑ j, (s j - unitAt v j) := by
        simp [sum_sub_distrib,he]
      obtain ⟨A,ha,hr,hs⟩ := transport hD he' take
      refine ⟨fun i j => A i j + arc u v i j,?_,?_,?_⟩
      · intro i j
        have hh := ha i j
        have h0 : 0 ≤ arc u v i j := by unfold arc unitAt; split <;> split <;> simp
        unfold D at hh
        dsimp only
        omega
      · intro i
        have hrow := hr i
        unfold row at hrow ⊢
        simp only [sum_add_distrib,hrow]
        change r i - unitAt u i + row (arc u v) i = r i
        simp
      · intro j
        simp [sum_add_distrib,hs j,arc,← sum_mul]
  · have z : ∀ i j, C i j = 0 := by
      intro i j
      exact le_antisymm (not_lt.mp fun hn => h ⟨i,j,hn⟩) (hC i j)
    refine ⟨fun _ _ => 0,by simp [z],?_,?_⟩
    · intro i
      have up := hc {i} ∅
      have lo := hc (univ.erase i) univ
      simp [box,z, sum_erase_eq_sub, he] at up lo
      simp [row]
      omega
    · intro j
      have lo := hc ∅ {j}
      have up := hc univ (univ.erase j)
      simp [box,z, sum_erase_eq_sub, he] at up lo
      simp
      omega
termination_by (total C).toNat
decreasing_by all_goals exact dec

end Zykov
