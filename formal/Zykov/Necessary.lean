import Zykov.Short
import Zykov.Sufficient

/-! Derive all numerical conditions from any graph in the premise. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] {A : Mat V} {n d : ℤ} {a : ℕ}

lemma regular.parity (r : regular A d) (h : Mask A) :
    ((Fintype.card V : ℤ)*d)%2 = 0 := by
  have e := handshake h.flip h.diag
  unfold regular at r
  simpa [total,r] using e

lemma necessary (nv : (Fintype.card V : ℤ) = n) (hd : 1 ≤ d)
    (f : feasible V d a) : Criteria n d a := by
  classical
  obtain ⟨A,h,r,b⟩ := f
  obtain ⟨S,l⟩ := largest_exists A
  have lo := l.cover h r
  rw [nv] at lo
  have hi := b S l.indep
  have par := r.parity h
  rw [nv] at par
  refine ⟨par,lo.trans (mul_le_mul_of_nonneg_right (by omega) (by omega)),?_,?_⟩
  · intro two odd
    subst a
    have e : boundedOn A univ 2 := fun T _ ht => b T ht
    have o : ((univ : Finset V).card : ℤ) % 2 ≠ 0 := by rwa [card_univ,nv]
    have t := triangle_bound h.anti r.on_all.anti (tri_of_bound h e) o
    rw [card_univ,nv] at t
    omega
  · intro _ short
    have eq : S.card = a := by
      by_contra bad
      have u : ((S.card : ℤ)+1)*(d+1) ≤ (a : ℤ)*(d+1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith only [lo,u,short,hd]
    have z := l.short_bound h r (by rw [eq,nv,short])
    by_cases d1 : d = 1
    · subst d
      omega
    omega

/-- Every independent set in a positive-degree regular graph has at most
min(⌊n/2⌋, n-d) vertices. This justifies normalizing a larger bound. -/
lemma independence_limit (h : Mask A) (r : regular A d) (pos : 0 < d)
    (less : d < (Fintype.card V : ℤ))
    {S : Finset V} (i : independent A S) :
    (S.card : ℤ) ≤ target (Fintype.card V) d := by
  classical
  have complete : ∀ u ∈ S, ∑ v ∈ Sᶜ, A u v = d := by
    intro u hu
    have e := sum_add_sum_compl S (A u)
    have z : ∑ v ∈ S, A u v = 0 := sum_eq_zero fun v hv => i u hu v hv
    rw [z,zero_add] at e
    exact e.trans (r u)
  have cr : box A S Sᶜ = (S.card : ℤ)*d := by
    unfold box
    rw [sum_congr rfl complete]
    simp
  have up : box A Sᶜ S ≤ (Sᶜ.card : ℤ)*d := by
    calc
      _ ≤ ∑ _ ∈ Sᶜ, d := by
        refine sum_le_sum fun u _ => ?_
        rw [← r u]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => h.nonneg u v)
      _ = _ := by simp
  rw [box_flip h.flip,cr] at up
  have bound := le_of_mul_le_mul_right up pos
  have sc := card_compl S
  have su := card_le_univ S
  refine le_min (by omega) ?_
  by_cases hh : S.Nonempty
  · obtain ⟨u,hu⟩ := hh
    have le : d ≤ ∑ _ ∈ Sᶜ, (1 : ℤ) := by
      rw [← complete u hu]
      exact sum_le_sum fun v _ => (h.bit u v).2
    simp only [sum_const,nsmul_eq_mul,mul_one] at le
    omega
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    omega

end Zykov
