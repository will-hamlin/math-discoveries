import Routing

/-! There are at most m² different pairs of slots. Given a single permutation
through m² blocks, every pair of bits at the far endpoint appeared earlier. -/
namespace Mex
variable {m p d w s S t u : ℕ}

theorem pair_returns (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    ∃ d, 0 < d ∧ d ≤ m*m ∧ (σ^d) x = x ∧ (σ^d) y = y := by
  let f : Fin (m*m+1) → Fin m × Fin m := fun i => ((σ^i.val) x,(σ^i.val) y)
  have b : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m*m+1)) := by simp
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f b
  have aux : ∀ i j : Fin (m*m+1), i.val < j.val → f i = f j →
      ∃ d, 0 < d ∧ d ≤ m*m ∧ (σ^d) x = x ∧ (σ^d) y = y := by
    intro a b lt eq
    refine ⟨b.val-a.val,by omega,by omega,?_⟩
    have ee := Prod.mk.inj eq
    have key (z : Fin m) (h : (σ^a.val) z = (σ^b.val) z) : (σ^(b.val-a.val)) z = z := by
      apply (σ^a.val).injective
      rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le lt.le]
      exact h.symm
    exact ⟨key x ee.1,key y ee.2⟩
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with lt | gt
  · exact aux i j lt e
  · exact aux j i gt e.symm

namespace Stream
variable (a : Stream m p)

theorem powers (s w : ℕ) (σ : Equiv.Perm (Fin m))
    (h : ∀ i < w, ∀ x : Fin m, a.bit (s+(i+1)*p) x ↔ a.bit (s+i*p) (σ x))
    (i d : ℕ) (le : i+d ≤ w) (x : Fin m) :
    a.bit (s+(i+d)*p) x ↔ a.bit (s+i*p) ((σ^d) x) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,← Nat.add_assoc]
    exact (h (i+d) (by omega) x).trans (ih (by omega) (σ x))

theorem two_bits (s : ℕ) (σ : Equiv.Perm (Fin m))
    (h : ∀ i < m*m, ∀ x : Fin m, a.bit (s+(i+1)*p) x ↔ a.bit (s+i*p) (σ x))
    (x y : ℕ) :
    ∃ i < m*m, (a.bit (s+m*m*p) x ↔ a.bit (s+i*p) x) ∧
      (a.bit (s+m*m*p) y ↔ a.bit (s+i*p) y) := by
  let trim := fun z : ℕ => (⟨min z (m-1),by have := a.width_pos;omega⟩ : Fin m)
  obtain ⟨d,pos,le,ex,ey⟩ := pair_returns σ (trim x) (trim y)
  have key (z : ℕ) (e : (σ^d) (trim z) = trim z) :
      a.bit (s+m*m*p) z ↔ a.bit (s+(m*m-d)*p) z := by
    by_cases b : z < m
    · have u := a.powers s (m*m) σ h (m*m-d) d (by omega) (trim z)
      rw [e,Nat.sub_add_cancel le,show (trim z).val = z from min_eq_left (by omega)] at u
      exact u
    · exact iff_of_false (fun c => b (a.bound _ _ c)) (fun c => b (a.bound _ _ c))
  exact ⟨m*m-d,by omega,key x ex,key y ey⟩

def witnessed (S t : ℕ) :=
  ∀ x y, ∃ u, (S ≤ u ∧ u < t) ∧ t % p = u % p ∧
    (a.bit t x ↔ a.bit u x) ∧ (a.bit t y ↔ a.bit u y)

theorem witness (b : S+m*m*p ≤ t) (g : a.good (fun u => S ≤ u ∧ u < t)) :
    a.witnessed S t := by
  let v := t-m*m*p
  have e : t = v+m*m*p := by unfold v; omega
  have inside : ∀ i, i < m*m → ∀ h < p, S ≤ v+i*p+h ∧ v+i*p+h < t := by
    intro i hi h hp
    have le := Nat.mul_le_mul_right p (show i+1 ≤ m*m by omega)
    rw [Nat.succ_mul] at le
    omega
  obtain ⟨σ,r⟩ := a.block g v (fun i => i < m*m) inside
  intro x y
  obtain ⟨i,hi,xx,yy⟩ := a.two_bits v σ r x y
  have z := inside i hi 0 a.period_pos
  refine ⟨v+i*p,z,?_,?_,?_⟩
  · rw [e,phase_mul,phase_mul]
  · rw [e]; exact xx
  · rw [e]; exact yy

end Stream
end Mex
