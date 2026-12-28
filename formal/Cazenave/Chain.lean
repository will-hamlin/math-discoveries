import Cazenave.Arms

/-! Reuse the degree and path-weight lemmas of the diameter proof.
The path coordinate here is used on the path only. The levels used
for nearby vertices will be distances from the common starting point. -/
namespace RadiusGap
open SimpleGraph Finset DiameterGap RandicGap
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V}

def points (f : ℕ → V) (n : ℕ) := (range (n+1)).image f

theorem in_points {v : V} : v ∈ points f n ↔ ∃ i ≤ n, f i = v := by
  simp [points]

private def atIndex (f : ℕ → V) (n : ℕ) (v : V) : ℤ :=
  if h : ∃ i ≤ n, f i = v then (h.choose:ℤ) else 0

private def nearby (n i : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun j ↦ i=j+1 ∨ j=i+1)

private theorem near {i j : ℕ} : j ∈ nearby n i ↔ j ≤ n ∧ (i=j+1 ∨ j=i+1) := by
  simp [nearby]

private theorem near_card {i : ℕ} (hi : i ≤ n) (hn : 0 < n) :
    (nearby n i).card = if i=0 ∨ i=n then 1 else 2 := by
  by_cases h0 : i = 0
  · have h : nearby n i = {1} := by ext j; rw [near,mem_singleton]; omega
    rw [h]
    simp [h0]
  by_cases he : i = n
  · have h : nearby n i = {n-1} := by ext j; rw [near,mem_singleton]; omega
    rw [h]
    simp [he]
  have h : nearby n i = {i-1,i+1} := by ext j; rw [near,mem_insert,mem_singleton]; omega
  have hne : i-1 ≠ i+1 := by omega
  simp [h,h0,he,hne]

namespace Chain
variable (h : Chain G n f)
include h

theorem count : (points f n).card = n+1 := by
  have hi : Set.InjOn f ↑(range (n+1)) := fun i hi j hj ↦
    h.inject _ (Nat.lt_succ_iff.mp (mem_range.mp hi)) _ (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [points,card_image_of_injOn hi,card_range]

private theorem position {i : ℕ} (hi : i ≤ n) : atIndex f n (f i) = (i:ℤ) := by
  have hm : ∃ j ≤ n, f j = f i := ⟨i,hi,rfl⟩
  unfold atIndex
  rw [dif_pos hm,h.inject _ hm.choose_spec.1 i hi hm.choose_spec.2]

private theorem degree {i : ℕ} (hi : i ≤ n) (hn : 0 < n) :
    deg G (points f n) (f i) = if f i = f 0 ∨ f i = f n then 1 else 2 := by
  have he : nbr G (points f n) (f i) = (nearby n i).image f := by
    ext v
    rw [mem_nbr,in_points,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,e⟩
      exact ⟨j,near.mpr ⟨hj,(h.links i hi j hj).mp e⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,(near.mp hj).1,rfl⟩,(h.links i hi j (near.mp hj).1).mpr (near.mp hj).2⟩
  have hinj : Set.InjOn f ↑(nearby n i) := fun j hj k hk ↦
    h.inject _ (near.mp hj).1 _ (near.mp hk).1
  have hz : f i = f 0 ↔ i = 0 :=
    ⟨h.inject _ hi _ (Nat.zero_le _),congrArg f⟩
  have ht : f i = f n ↔ i = n := ⟨h.inject _ hi _ le_rfl,congrArg f⟩
  rw [deg,he,card_image_of_injOn hinj,near_card hi hn,hz,ht]
  split <;> norm_num

theorem path (hn : 3 ≤ n) :
    ∃ k, Spine G (points f n) (points f n) k (f 0) (f n) := by
  refine ⟨atIndex f n,subset_rfl,in_points.mpr ⟨0,Nat.zero_le _,rfl⟩,
    in_points.mpr ⟨n,le_rfl,rfl⟩,?_,?_,?_,?_⟩
  · rw [h.position (Nat.zero_le _),h.position le_rfl]
    omega
  · intro u hu v hv he
    obtain ⟨i,hi,rfl⟩ := in_points.mp hu
    obtain ⟨j,hj,rfl⟩ := in_points.mp hv
    rw [h.position hi,h.position hj]
    have := (h.links _ hi _ hj).mp he
    unfold Close
    omega
  · intro u hu v hv he
    obtain ⟨i,hi,rfl⟩ := in_points.mp hu
    obtain ⟨j,hj,rfl⟩ := in_points.mp hv
    rw [h.position hi,h.position hj] at he
    exact congrArg f (by omega)
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := in_points.mp hu
    exact h.degree hi (by omega)

end Chain
end
end RadiusGap
