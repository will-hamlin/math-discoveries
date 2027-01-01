import Profiles

/-! Reduce a shared prime in one of two cycle lengths. This frees at least
one slot without increasing the number of parts or losing any period. -/
namespace Mex
open Finset Function
open scoped Classical
noncomputable section
variable {d e m z a b r g k : ℕ} {S : Finset ℕ}

def Fits (m z : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 0 < i) ∧ S.card ≤ min z (m-z) ∧ (∑ i ∈ S, i) < m

def Factor (m z k : ℕ) : Prop :=
  k = m ∨ ∃ S : Finset ℕ, Fits m z S ∧ k = S.lcm id

theorem factor_pos (hm : 0 < m) (h : Factor m z k) : 0 < k := by
  rcases h with rfl | ⟨s,hs,rfl⟩
  · exact hm
  have pos : ∏ i ∈ s, i > 0 := prod_pos hs.1
  have dv : s.lcm id ∣ ∏ i ∈ s, i :=
    Finset.lcm_dvd (fun i hi => dvd_prod_of_mem (fun j => j) hi)
  exact Nat.pos_of_dvd_of_pos dv pos

def CanCut (d e : ℕ) :=
  ∃ x, 0 < x ∧ x < d ∧ ∀ N, e ∣ N → x ∣ N → d ∣ N

theorem cut_prime (pr : Nat.Prime r) (notd : ¬ r ∣ a)
    (hg : 0 < g) (ha : 0 < a) (h : r ∣ g) (he : g ∣ e) : CanCut (g*a) e := by
  obtain ⟨u,hu⟩ := h
  subst g
  have up : 0 < u := Nat.pos_of_mul_pos_left hg
  have small : u < r*u := by
    simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
  refine ⟨u*a,Nat.mul_pos up ha,Nat.mul_lt_mul_of_pos_right small ha,?_⟩
  intro N en xn
  obtain ⟨j,rfl⟩ := xn
  have c : r*u ∣ u*a*j := dvd_trans he en
  rw [Nat.mul_comm r u,Nat.mul_assoc] at c
  have v : r ∣ j := (pr.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left up c)).resolve_left notd
  obtain ⟨t,rfl⟩ := v
  exact ⟨t,by ring⟩

theorem cut_one (hd : 0 < d) (he : 0 < e) (h : ¬ Nat.Coprime d e) :
    CanCut d e ∨ CanCut e d := by
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d e ≠ 1 from h)
  have pg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have co := Nat.coprime_div_gcd_div_gcd pg
  have a := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  by_cases c : r ∣ d / d.gcd e
  · have nc : ¬r ∣ e / d.gcd e := by
      intro x
      have := Nat.dvd_gcd c x
      rw [co.gcd_eq_one] at this
      exact pr.not_dvd_one this
    have t := cut_prime pr nc pg (Nat.pos_of_mul_pos_left (b.symm ▸ he :
      0 < d.gcd e * (e / d.gcd e))) dr (Nat.gcd_dvd_left d e)
    rw [b] at t
    exact .inr t
  have t := cut_prime pr c pg (Nat.pos_of_mul_pos_left (show 0 < d.gcd e * (d / d.gcd e) by
    rw [a];exact hd)) dr (Nat.gcd_dvd_right d e)
  rw [a] at t
  exact .inl t

theorem reduce (pos : ∀ i ∈ S, 0 < i) (count : S.card ≤ min z (m-z))
    (sum : (∑ i ∈ S, i) ≤ m) (hd : d ∈ S) (he : e ∈ S) (ne : d ≠ e)
    (cut : CanCut d e) : ∃ T, Fits m z T ∧ S.lcm id ∣ T.lcm id := by
  obtain ⟨x,xp,xl,back⟩ := cut
  let T := insert x (S.erase d)
  have kept (i : ℕ) (hi : i ∈ S) (n : i ≠ d) : i ∈ T :=
    mem_insert_of_mem (mem_erase.mpr ⟨n,hi⟩)
  have c := card_insert_le x (S.erase d)
  rw [card_erase_add_one hd] at c
  have small : (∑ i ∈ T, i) ≤ x + ∑ i ∈ S.erase d, i := by
    unfold T
    by_cases h : x ∈ S.erase d
    · rw [insert_eq_of_mem h];omega
    rw [sum_insert h]
  have eq := sum_erase_add S (fun i => i) hd
  refine ⟨T,⟨?_,c.trans count,by omega⟩,Finset.lcm_dvd ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact xp
    · exact pos i (mem_of_mem_erase h)
  intro i hi
  by_cases n : i = d
  · subst i
    exact back _ (Finset.dvd_lcm (f := id) (kept e he ne.symm))
      (Finset.dvd_lcm (f := id) (show x ∈ T from mem_insert_self _ _))
  exact Finset.dvd_lcm (kept i hi n)

end
end Mex
