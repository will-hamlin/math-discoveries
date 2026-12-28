import Cazenave.Graph
import Cazenave.Incidence
import Cazenave.Layers

/-!
Graph geometry for a long shortest path. Only adjacency, the path degrees,
the level map, and the endpoint separation are used. The level need not be
defined by a particular graph-distance implementation.
-/
namespace DiameterGap
open Real Finset RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {V : Type*} (G : SimpleGraph V) (S P : Finset V) (l : V → ℤ) (a b : V)

structure Spine : Prop where
  sub : P ⊆ S
  left : a ∈ P
  right : b ∈ P
  sep : l a + 3 ≤ l b
  step : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → Close 1 (l u) (l v)
  inj : Set.InjOn l P
  path : ∀ u ∈ P, deg G P u = if u = a ∨ u = b then 1 else 2

def special := nbr G P a ∪ nbr G P b
def costDen (v : V) : ℝ := if v ∈ special G P a b then 72 else 120
def pathWeight (v : V) : ℝ := weight G P v * row G P (weight G P) v

theorem deg_nonneg (v : V) : 0 ≤ deg G S v := by unfold deg; positivity

theorem weight_nonneg (v : V) : 0 ≤ weight G S v := by unfold weight; positivity

private theorem small_band {j : ℤ} (hinj : Set.InjOn l P) :
    (P.filter fun v ↦ Close 1 j (l v)).card ≤ 3 := by
  let F := P.filter fun i ↦ Close 1 j (l i)
  have hsub : F.image l ⊆ Finset.Icc (j-1) (j+1) := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr (mem_filter.mp hv).2
  have hi : Set.InjOn l F := fun _ hx _ hy he ↦
    hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  have h := card_le_card hsub
  rw [card_image_of_injOn hi, Int.card_Icc] at h
  change F.card ≤ 3
  omega

variable {G S P l a b}

namespace Spine

variable (path : Spine G S P l a b)
include path

theorem ne : a ≠ b := by
  have h := path.sep
  intro e; rw [e] at h; omega

theorem ends_near : ¬G.Adj a b := by
  intro h
  have h1 := path.step _ (path.sub path.left) _ (path.sub path.right) h
  have h2 := path.sep
  unfold Close at h1
  omega

theorem separate : Disjoint (nbr G P a) (nbr G P b) := by
  rw [disjoint_left]
  intro i ha hb
  obtain ⟨hi,h₁⟩ := mem_nbr.mp ha
  have h₂ := (mem_nbr.mp hb).2
  have h₃ := path.step _ (path.sub path.left) _ (path.sub hi) h₁
  have h₄ := path.step _ (path.sub path.right) _ (path.sub hi) h₂
  have h₅ := path.sep
  unfold Close at h₃ h₄
  omega

theorem special_card : (special G P a b).card = 2 := by
  have ha : deg G P a = 1 := by rw [path.path _ path.left, if_pos (Or.inl rfl)]
  have hb : deg G P b = 1 := by rw [path.path _ path.right, if_pos (Or.inr rfl)]
  have ea : (nbr G P a).card = 1 := by unfold deg at ha; exact_mod_cast ha
  have eb : (nbr G P b).card = 1 := by unfold deg at hb; exact_mod_cast hb
  unfold special
  rw [card_union_of_disjoint path.separate,ea,eb]

omit path in
theorem special_sub : special G P a b ⊆ P :=
  union_subset (nbr_sub G P a) (nbr_sub G P b)

theorem count_small : (P.filter fun i ↦ costDen G P a b i = 72).card ≤ 2 := by
  have hsub : (P.filter fun i ↦ costDen G P a b i = 72) ⊆ special G P a b := by
    intro v hv
    have h := (mem_filter.mp hv).2
    by_contra hn
    norm_num [costDen,hn] at h
  exact (card_le_card hsub).trans path.special_card.le

theorem path_deg {v : V} (hv : v ∈ P) : 1 ≤ deg G P v := by
  rw [path.path v hv]
  split <;> norm_num

theorem off_neighbors {v : V} (hv : v ∈ S) : deg G P v ≤ 3 := by
  have h : nbr G P v ⊆ P.filter (fun i ↦ Close 1 (l v) (l i)) := by
    intro i hi
    obtain ⟨hu,he⟩ := mem_nbr.mp hi
    exact mem_filter.mpr ⟨hu,path.step _ hv _ (path.sub hu) he⟩
  unfold deg
  exact_mod_cast (card_le_card h).trans (small_band P l path.inj)

theorem degree_level {v : V} (hv : v ∈ S) : deg G S v ≤ 2 + pop (S \ P) l 1 (l v) := by
  let f := fun u ↦ Close 1 (l v) (l u)
  have hsub : insert v (nbr G S v) ⊆ P.filter f ∪ (S \ P).filter f := by
    intro u hu
    obtain ⟨hs,hc⟩ : u ∈ S ∧ f u := by
      rcases mem_insert.mp hu with rfl|hu'
      · exact ⟨hv,by unfold f Close; omega⟩
      · obtain ⟨hs',he⟩ := mem_nbr.mp hu'
        exact ⟨hs',path.step _ hv _ hs' he⟩
    by_cases h : u ∈ P
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,h⟩,hc⟩)
  have hn : v ∉ nbr G S v := fun h ↦ G.irrefl (mem_nbr.mp h).2
  have h := (card_le_card hsub).trans (card_union_le ..)
  rw [card_insert_of_notMem hn] at h
  have h₁ : (P.filter f).card ≤ 3 := small_band P l path.inj
  have h₂ : (nbr G S v).card ≤ 2 + ((S \ P).filter f).card := by omega
  unfold deg pop
  exact_mod_cast h₂

theorem degree_off {v : V} (hv : v ∈ S) :
    deg G S v ≤ 2 + ((S \ P).card:ℝ) := by
  refine (path.degree_level hv).trans (add_le_add_right ?_ _)
  unfold pop
  exact_mod_cast card_filter_le _ _

theorem edge_max {v u : V} (hv : v ∈ S) (hu : u ∈ S) (he : G.Adj v u) :
    √(deg G S u) ≤ radius (S \ P) l (l v) :=
  Real.sqrt_le_sqrt ((path.degree_level hu).trans
    (add_le_add_right (pop_step _ l 1 (path.step _ hv _ hu he)) _))

private theorem formula_weight {v : V} (hv : v ∈ P) :
    weight G P v = √2/2 + (if v=a then 1-√2/2 else 0) +
      (if v=b then 1-√2/2 else 0) := by
  have he : 1 / √(2:ℝ) = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [weight, path.path _ hv]
  by_cases ha : v=a
  · subst v; simp [path.ne]
  by_cases hb : v=b
  · subst v; simp [ha]
  · simp [ha,hb,he]

theorem path_row {i : V} (hi : i ∈ P) :
    row G P (weight G P) i = deg G P i * (√2/2) +
      (if i ∈ special G P a b then 1-√2/2 else 0) := by
  have hw := row_congr (G:=G) (S:=P) (v:=i) (g:=fun v ↦ √2/2 +
    (if v=a then 1-√2/2 else 0) + (if v=b then 1-√2/2 else 0))
    (fun v hv ↦ path.formula_weight (nbr_sub G P i hv))
  have ha : a ∈ nbr G P i ↔ i ∈ nbr G P a :=
    ⟨fun h ↦ mem_nbr.mpr ⟨hi,(mem_nbr.mp h).2.symm⟩,
     fun h ↦ mem_nbr.mpr ⟨path.left,(mem_nbr.mp h).2.symm⟩⟩
  have hb : b ∈ nbr G P i ↔ i ∈ nbr G P b :=
    ⟨fun h ↦ mem_nbr.mpr ⟨hi,(mem_nbr.mp h).2.symm⟩,
     fun h ↦ mem_nbr.mpr ⟨path.right,(mem_nbr.mp h).2.symm⟩⟩
  rw [hw,row,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hd : i ∈ nbr G P a → i ∉ nbr G P b := fun h h' ↦ disjoint_left.mp path.separate h h'
  by_cases h₁ : i ∈ nbr G P a
  · have h₂ := hd h₁
    simp [deg,ha,hb,h₁,h₂,special]
  · by_cases h₂ : i ∈ nbr G P b <;> simp [deg,ha,hb,h₁,h₂,special]

theorem profile {i : V} (hi : i ∈ P) :
    Profile (√(deg G P i)) (pathWeight G P i) (costDen G P a b i) := by
  unfold pathWeight costDen
  rw [weight,path.path i hi]
  have hrow := path.path_row hi
  rw [path.path i hi] at hrow
  split
  next he =>
    have hn : i ∉ special G P a b := by
      have h := path.ends_near
      have h' : ¬G.Adj b a := fun e ↦ h e.symm
      rcases he with rfl|rfl <;> simp [special,h,h']
    rw [if_pos he,if_neg hn] at hrow
    refine Or.inl ⟨Real.sqrt_one,?_,if_neg hn⟩
    simp only [Real.sqrt_one,div_one,one_mul,add_zero] at hrow ⊢
    linarith
  next he =>
    rw [if_neg he] at hrow
    right
    refine ⟨rfl,?_⟩
    have ht : 0 < √(2:ℝ) := by positivity
    by_cases h : i ∈ special G P a b
    · rw [if_pos h] at hrow
      refine Or.inr ⟨?_,if_pos h⟩
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · rw [if_neg h] at hrow
      refine Or.inl ⟨?_,if_neg h⟩
      field_simp
      linarith

theorem path_form :
    form G P (weight G P) (weight G P) = (P.card:ℝ) - 1 + 2*√2 - 2 := by
  have point : ∀ i ∈ P, pathWeight G P i =
      1 + (if i=a then √2/2-1 else 0) + (if i=b then √2/2-1 else 0) +
        (if i ∈ special G P a b then (√2-1)/2 else 0) := by
    intro i hi
    have hp := path.profile hi
    have hd := path.path i hi
    have hroot : (1:ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have htip : (if i=a then √(2:ℝ)/2-1 else 0) + (if i=b then √(2:ℝ)/2-1 else 0) =
        if i=a ∨ i=b then √(2:ℝ)/2-1 else 0 := by
      by_cases ha : i=a
      · subst i; simp [path.ne]
      · simp [ha]
    rw [add_assoc (1:ℝ) (if i=a then _ else _) (if i=b then _ else _),htip]
    unfold Profile costDen at hp
    rw [hd] at hp
    rcases hp with ⟨he,hw,hB⟩ | ⟨he,⟨hw,hB⟩ | ⟨hw,hB⟩⟩ <;>
      split_ifs at he hB ⊢ <;> norm_num at he <;> norm_num at hB <;> linarith
  have he : P.filter (fun i ↦ i ∈ special G P a b) = special G P a b := by
    ext v
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨special_sub h,h⟩⟩
  change (∑ i ∈ P,pathWeight G P i) = _
  rw [sum_congr rfl point,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← sum_filter (s:=P) (p:=fun i ↦ i ∈ special G P a b),he]
  simp [path.left,path.right,path.special_card]
  ring

end Spine
end
end DiameterGap
