import Packing

/-!
A strict containment between profiles forces a spare slot. In a saturated
packing the two periods must be different, since rotations have equal
weight. They cannot be coprime, by the Chinese remainder theorem.
-/
namespace Mex
open Finset Function
open scoped Classical
noncomputable section
variable {u v : Word}

theorem unequal_rotation (link : ∀ t, v t → u t) (yes : u 0) (no : ¬v 0)
    (pos : 0 < lengthOf u) (k : ℕ) : v ≠ slide^[k] u := by
  intro h
  have step : ∀ i, u (i+k) → u i := by
    intro i
    rw [← slide_apply u k i,← h]
    exact link i
  have bad : ∀ i, ¬ u ((i+1)*k) := by
    intro i
    induction i with
    | zero =>
      rw [Nat.zero_add,Nat.one_mul,← Nat.zero_add k,← slide_apply u k 0,← h]
      exact no
    | succ i ih =>
      rw [Nat.succ_mul]
      exact mt (step _) ih
  have eq := ((slide_cycle (s := u)).mp (dvd_mul_right (lengthOf u) k)) 0
  rw [Nat.zero_add] at eq
  have ne := bad (lengthOf u-1)
  rw [Nat.sub_add_cancel pos] at ne
  exact ne (eq.mpr yes)

theorem common_factor (link : ∀ t, v t → u t)
    (x : 1 < lengthOf u) (y : 1 < lengthOf v) :
    ¬ Nat.Coprime (lengthOf u) (lengthOf v) := by
  intro co
  have a : ∃ n, ¬ u n := by
    by_contra! all
    have dvd : lengthOf u ∣ 1 := slide_cycle.mpr (fun i => iff_of_true (all _) (all i))
    have := Nat.le_of_dvd (by decide) dvd
    omega
  have b : ∃ n, v n := by
    by_contra! all
    have dvd : lengthOf v ∣ 1 := slide_cycle.mpr (fun i => iff_of_false (all _) (all i))
    have := Nat.le_of_dvd (by decide) dvd
    omega
  obtain ⟨i,ui⟩ := a
  obtain ⟨j,vj⟩ := b
  obtain ⟨n,ni,nj⟩ := Nat.chineseRemainder co i j
  exact ui ((slide_mod ni).mp (link n ((slide_mod nj).mpr vj)))

namespace Profiles
variable {m : ℕ} (b : Profiles m)

theorem spare (i j : Fin m) (link : ∀ t, b.word j t → b.word i t)
    (yes : b.word i 0) (no : ¬ b.word j 0) :
    ∃ S, Fits m b.weight S ∧ b.lengths.lcm id ∣ S.lcm id := by
  have pos : ∀ x ∈ b.lengths, 0 < x :=
    fun _ h => lt_trans Nat.zero_lt_one (b.mem_lengths.mp h).1
  rcases lt_or_eq_of_le b.fit with l | eq
  · exact ⟨b.lengths,⟨pos,b.number,l⟩,dvd_refl _⟩
  obtain ⟨large,one⟩ := b.full eq
  have ne : b.size i ≠ b.size j := by
    intro e
    obtain ⟨k,_,h⟩ := mem_image.mp (one i j e)
    exact unequal_rotation link yes no (b.size_pos i) k h.symm
  have fi := b.mem_lengths.mpr ⟨large i,i,rfl⟩
  have fj := b.mem_lengths.mpr ⟨large j,j,rfl⟩
  have co := common_factor link (large i) (large j)
  rcases cut_one (b.size_pos i) (b.size_pos j) co with c | c
  · exact reduce pos b.number eq.le fi fj ne c
  exact reduce pos b.number eq.le fj fi ne.symm c

theorem from_lengths {k : ℕ} (h : b.lengths.lcm id ∣ k) (i : Fin m) :
    b.word i k ↔ b.word i 0 := by
  have dv : lengthOf (b.word i) ∣ k := by
    rcases eq_or_lt_of_le (show 1 ≤ b.size i from b.size_pos i) with e | lt
    · change b.size i ∣ k
      rw [← e]
      exact one_dvd _
    exact dvd_trans (Finset.dvd_lcm (f := id) (b.mem_lengths.mpr ⟨lt,i,rfl⟩)) h
  simpa only [Nat.zero_add] using (slide_cycle.mp dv) 0

end Profiles
end
end Mex
