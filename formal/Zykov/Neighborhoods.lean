import Zykov.Triangle

/-! Counting closed neighborhoods of a maximum independent set. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Mat V} {d : ℤ} {S K : Finset V}

def closed (A : Mat V) (u : V) := insert u (neighbors A univ u)
def avoid (A : Mat V) (K : Finset V) := univ.filter fun v => K ∩ closed A v = ∅

lemma mem_closed {u v : V} : v ∈ closed A u ↔ v = u ∨ A u v = 1 := by
  simp [closed,neighbors]

lemma closed_flip (h : Mask A) {u v : V} : v ∈ closed A u ↔ u ∈ closed A v := by
  rw [mem_closed,mem_closed,eq_comm,h.flip]

lemma mem_avoid {u : V} :
    u ∈ avoid A K ↔ ∀ k ∈ K, k ∉ closed A u := by
  simp [avoid,Finset.ext_iff]

omit [DecidableEq V] in
lemma regular.on_all (r : regular A d) : restricted A univ d := fun u _ => r u

lemma closed_card (h : Mask A) (r : regular A d) (u : V) :
    ((closed A u).card : ℤ) = d+1 := by
  have ne : u ∉ neighbors A univ u := by simp [neighbors,h.diag u]
  rw [closed,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,nbr_count h r.on_all (mem_univ _)]

lemma cover_count (h : Mask A) (r : regular A d) (K : Finset V) :
    ∑ v, ((K ∩ closed A v).card : ℤ) = (K.card : ℤ)*(d+1) := by
  have a : ∀ v, ((K ∩ closed A v).card : ℤ) =
      ∑ u ∈ K, if v ∈ closed A u then (1 : ℤ) else 0 := by
    intro v
    have eq : K ∩ closed A v = K.filter (fun u => v ∈ closed A u) := by
      ext u
      simp only [mem_inter,mem_filter,closed_flip h (u := v)]
    rw [eq,sum_boole]
  have b : ∀ u, (∑ v, if v ∈ closed A u then (1 : ℤ) else 0) = d+1 := by
    intro u
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,closed_card h r]
  simp only [a]
  rw [sum_comm]
  simp [b]

structure Largest (A : Mat V) (S : Finset V) : Prop where
  indep : independent A S
  greatest : ∀ T, independent A T → T.card ≤ S.card

omit [DecidableEq V] in
lemma largest_exists (A : Mat V) : ∃ S, Largest A S := by
  classical
  let sets := univ.powerset.filter (independent A)
  have ne : sets.Nonempty := ⟨∅,by simp [sets,independent]⟩
  obtain ⟨S,hs,e⟩ := exists_max_image sets Finset.card ne
  exact ⟨S,(mem_filter.mp hs).2,fun T ht => e T (by simp [sets,ht])⟩

lemma Largest.room (l : Largest A S) (h : Mask A) (sub : K ⊆ S)
    {T : Finset V} (ht : T ⊆ avoid A K) (i : independent A T) :
    K.card + T.card ≤ S.card := by
  have dj : Disjoint K T := by
    refine disjoint_left.mpr fun x hk hx => ?_
    exact mem_avoid.mp (ht hx) _ hk (mem_closed.mpr (Or.inl rfl))
  have sep : ∀ u ∈ T, ∀ v ∈ K, A u v = 0 := by
    intro u hu v hv
    have n : A u v ≠ 1 := fun e =>
      mem_avoid.mp (ht hu) _ hv (mem_closed.mpr (Or.inr e))
    have := h.bit u v
    omega
  rw [← card_union_of_disjoint dj]
  apply l.greatest
  intro u hu v hv
  rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
  · exact l.indep u (sub a) v (sub b)
  · rw [h.flip]
    exact sep v b u a
  · exact sep u a v b
  · exact i u a v b

lemma Largest.covered (l : Largest A S) (h : Mask A) (v : V) :
    1 ≤ ((S ∩ closed A v).card : ℤ) := by
  by_contra hc
  have e : S ∩ closed A v = ∅ := card_eq_zero.mp (by omega)
  have sub : ({v} : Finset V) ⊆ avoid A S := singleton_subset_iff.mpr (by simp [avoid,e])
  have t : independent A {v} := by simp [independent,h.diag v]
  have := l.room h (Subset.refl _) sub t
  simp at this

lemma Largest.cover (l : Largest A S) (h : Mask A) (r : regular A d) :
    (Fintype.card V : ℤ) ≤ (S.card : ℤ) * (d+1) := by
  have le : (∑ _ : V, (1 : ℤ)) ≤ ∑ v, ((S ∩ closed A v).card : ℤ) :=
    sum_le_sum fun v _ => l.covered h v
  simpa only [cover_count h r,sum_const,card_univ,nsmul_eq_mul,mul_one] using le

/-- With total excess one there is a unique vertex counted twice. -/
lemma Largest.one_extra (l : Largest A S) (h : Mask A) (r : regular A d)
    (order : (Fintype.card V : ℤ) = (S.card : ℤ)*(d+1)-1) :
    ∃ w, (S ∩ closed A w).card = 2 ∧ ∀ v, v ≠ w → (S ∩ closed A v).card = 1 := by
  let g := fun v => ((S ∩ closed A v).card : ℤ) - 1
  have nn : ∀ v, 0 ≤ g v := fun v => sub_nonneg.mpr (l.covered h v)
  have total : ∑ v, g v = 1 := by
    simp only [g,sum_sub_distrib,cover_count h r,sum_const,card_univ,nsmul_eq_mul,mul_one]
    omega
  have pos : (∑ _ : V, (0 : ℤ)) < ∑ v, g v := by simp [total]
  obtain ⟨w,_,pw⟩ := exists_lt_of_sum_lt pos
  have le : g w ≤ ∑ v, g v := single_le_sum (fun v _ => nn v) (mem_univ w)
  have eq : g w = 1 := by omega
  refine ⟨w,?_,fun v ne => ?_⟩
  · unfold g at eq
    omega
  · have ub : g v + g w ≤ ∑ v, g v := by
      have sub := sum_le_sum_of_subset_of_nonneg (f := g) (subset_univ ({v,w} : Finset V))
        (fun i _ _ => nn i)
      simpa [ne] using sub
    have z : g v = 0 := by have := nn v; omega
    unfold g at z
    omega

end Zykov
