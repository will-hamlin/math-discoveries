import Rules

/-! Recover every factor from a recurring change in the observed deviations.
This tests arbitrary late shifts rather than just periods known in advance
to be multiples of the input period. -/
namespace Mex.Plan
open Finset
open scoped Classical
noncomputable section
variable {p z w t b k i d j n : ℕ} {S : Finset ℕ} (a : Plan p z S)

def bump (t : ℕ) := if a.signal t then a.step (t%p) else 0

theorem seq_bump (t : ℕ) : a.seq (z+t) = t + a.bump t := by
  rw [a.seq_at,emit,bump]
  split
  · rfl
  · omega

theorem bump_at (n : ℕ) (l : i < p) :
    a.bump (n*p+i) = if a.onAt n i then a.step i else 0 := by
  rw [bump,a.signal_at _ l,rem _ l]

theorem tag (hd : d ∈ S) :
    ∃ i < p, ∀ t,
      (a.bump t = p+1-d ∧ a.bump (t+p) = 0) ↔
      t%p=i ∧ t/p%d=0 := by
  obtain ⟨i,li,v,one,fall⟩ := a.mark d hd
  have lt : 0 < p+1-d := by omega
  have key : ∀ j < p, a.step j = p+1-d ↔ j+1-a.dest j = d := by
    intro j lj
    have := a.forward j lj
    unfold step
    omega
  refine ⟨i,li,?_⟩
  intro t
  obtain ⟨n,j,lj,rfl⟩ : ∃ n j, j < p ∧ t=n*p+j :=
    ⟨_,_,Nat.mod_lt t (show 0 < p by omega),(split_time p t).symm⟩
  rw [show n*p+j+p=(n+1)*p+j by rw [Nat.succ_mul];omega,
    a.bump_at _ lj,a.bump_at _ lj,rem _ lj,block_id _ lj]
  have pos := (a.size_step lj).1
  by_cases e : j=i
  · subst j
    have val := (key i li).mpr v
    rw [val,← fall]
    by_cases yes : a.onAt n i <;> by_cases next : a.onAt (n+1) i <;>
      simp [yes,next,ne_of_gt lt,ne_of_lt lt]
  have ne : a.step j ≠ p+1-d := fun h => e (one j lj ((key j lj).mp h))
  constructor
  · intro h
    have := h.1
    split at this <;> omega
  · intro h;exact False.elim (e h.1)

theorem necessary (pos : 0 < p) (hd : d ∈ S)
    (h : ∀ n ≥ b, a.seq (n+k) = a.seq n + k) :
    p ∣ k ∧ d ∣ k/p := by
  obtain ⟨i,l,tag⟩ := a.tag hd
  let t := (b*d)*p+i
  have long := a.long d hd
  have bt : b ≤ t := by
    have := Nat.le_mul_of_pos_right b (show 0 < d by omega)
    have := Nat.le_mul_of_pos_right (b*d) pos
    unfold t
    omega
  have repeat_bump : ∀ x ≥ t, a.bump (x+k) = a.bump x := by
    intro x xl
    have e := h (z+x) (by omega)
    rw [Nat.add_assoc,seq_bump,seq_bump] at e
    omega
  have a₁ : t%p=i ∧ t/p%d=0 := by
    unfold t
    rw [rem _ l,block_id _ l,Nat.mul_mod_left]
    exact ⟨rfl,rfl⟩
  have a₂ : (t+k)%p=i ∧ (t+k)/p%d=0 := by
    rw [← tag,repeat_bump _ le_rfl,show t+k+p=t+p+k by omega,repeat_bump _ (by omega)]
    exact (tag _).mpr a₁
  obtain ⟨u,e⟩ := shift_by (show t ≤ t+k by omega) (a₁.1.trans a₂.1.symm)
  have same : k=u*p := Nat.add_left_cancel e
  refine ⟨dvd_of_mul_left_eq _ same.symm,?_⟩
  have l₁ : d ∣ t/p := Nat.dvd_of_mod_eq_zero a₁.2
  have l₂ : d ∣ (t+k)/p := Nat.dvd_of_mod_eq_zero a₂.2
  rw [same,Nat.add_mul_div_right _ _ pos] at l₂
  rw [same,Nat.mul_div_cancel _ pos]
  exact (Nat.dvd_add_iff_right l₁).mpr l₂

theorem mandatory (pos : 0 < p) (ne : S.Nonempty)
    (h : ∀ n ≥ b, a.seq (n+k) = a.seq n + k) :
    S.lcm id * p ∣ k := by
  obtain ⟨d,hd⟩ := ne
  have dvd : S.lcm id ∣ k/p := Finset.lcm_dvd (fun _ hi => (a.necessary pos hi h).2)
  have e : S.lcm id * p ∣ k/p*p := Nat.mul_dvd_mul_right dvd p
  rwa [Nat.div_mul_cancel (a.necessary pos hd h).1] at e

end
end Mex.Plan
