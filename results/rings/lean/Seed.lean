import Reverse

/-!
The all-full pair describes gap zero. An auxiliary negative layer of
ordered two-part partitions lets the same reversible step handle a gap
of length one, where the two ends lead into the same room.
-/
namespace Rings
open Rooms
open Classical
noncomputable section
variable {m : Nat}

def Split (p : Tip m) := Valid p ∧ Covers p ∧ ∀ i, p.1 i → ¬ p.2 i
def seed (m : Nat) : Frame m := (Split, fun p => p = filled)

theorem split_anti : Anti (Split (m := m)) := by
  intro p hp
  refine ⟨hp,?_⟩
  intro q hq l
  apply l.antisymm
  constructor
  · intro i hi
    exact (hp.2.1 i).resolve_right fun h => hq.2.2 i hi (l.2 i h)
  · intro i hi
    exact (hp.2.1 i).resolve_left fun h => hq.2.2 i (l.1 i h) hi

theorem seed_ok (hm : 0 < m) : Coherent (seed m) := by
  refine ⟨split_anti,fun _ hp => ⟨hp,fun _ hq _ => hp.trans hq.symm⟩,?_,?_⟩
  · intro p hp
    refine ⟨hp.1,?_⟩
    rintro ⟨q,hq,h⟩
    change q = filled at hq
    subst q
    rcases h with ⟨a,_⟩ | ⟨_,b⟩
    · obtain ⟨i,hi⟩ := present.mp hp.1.2
      exact hp.2.2 i (a i trivial) hi
    · obtain ⟨i,hi⟩ := present.mp hp.1.1
      exact hp.2.2 i hi (b i trivial)
  · intro p hp
    change p = filled at hp
    subst p
    exact full_valid hm

def orbit (m d : Nat) := run (seed m) d
def layer (d : Nat) : Layer m := (orbit m d).2
def eligible : Nat → Layer m
  | 0 => Valid
  | d+1 => Free (orbit m d)

theorem first_half (m d : Nat) : (orbit m (d+1)).1 = layer d := rfl

theorem by_max (hm : 0 < m) (d : Nat) (p : Tip m) :
    layer d p ↔ Maximal (eligible d) p := by
  cases d with
  | zero =>
    change p = filled ↔ Maximal Valid p
    constructor
    · rintro rfl
      exact ⟨full_valid hm, fun q _ h => h.antisymm (le_all _)⟩
    · intro h
      exact h.2 _ (full_valid hm) (le_all _)
  | succ d => exact Iff.rfl

theorem eligible_valid {d : Nat} {p : Tip m} (h : eligible d p) : Valid p := by
  cases d with
  | zero => exact h
  | succ => exact h.1.1

/-- The one vacant room can be completed exactly when the two old
neighbors jointly cover every label. -/
theorem one {p : Tip m} (hp : Valid p) : eligible 1 p ↔ ¬ Covers p := by
  change ((Valid p ∧ ¬∃ q, q = filled ∧ Cross p q) ∧ ¬∃ q, Split q ∧ Le q p) ↔ _
  constructor
  · rintro ⟨⟨_,h⟩,k⟩ hc
    have hn : (fun i => ¬p.1 i) ≠ empty := by
      intro e
      apply h
      refine ⟨filled,rfl,Or.inl ⟨?_,below_all _⟩⟩
      intro i _
      apply Classical.byContradiction
      intro hi
      exact show empty i from e ▸ (show (fun j => ¬p.1 j) i from hi)
    refine k ⟨(p.1,fun i => ¬p.1 i),⟨⟨hp.1,hn⟩,fun i => Classical.em _,
      fun _ hi hh => hh hi⟩,below_refl _,?_⟩
    intro i hi
    exact (hc i).resolve_left hi
  · intro h
    refine ⟨⟨hp,?_⟩,?_⟩
    · rintro ⟨q,rfl,(⟨a,_⟩|⟨_,b⟩)⟩
      · exact h fun i => Or.inl (a i trivial)
      · exact h fun i => Or.inr (b i trivial)
    · rintro ⟨q,hq,l⟩
      exact h fun i => Or.imp (l.1 i) (l.2 i) (hq.2.1 i)

theorem two_or_more {d : Nat} {p : Tip m} (hp : Valid p) :
    eligible (d+2) p ↔
      (¬∃ q, layer (d+1) q ∧ Cross p q) ∧ (¬∃ q, layer d q ∧ Le q p) := by
  change ((Valid p ∧ _) ∧ _) ↔ _
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hp,h.1⟩,h.2⟩⟩

def Candidate (d : Nat) (same : Prop) (p : Tip m) :=
  eligible d p ∧ (same → p.1 = p.2)

def EndLoss (d : Nat) (same : Prop) := Maximal (Candidate (m := m) d same)

theorem separate {same : Prop} (hs : ¬same) (hm : 0 < m) (d : Nat) (p : Tip m) :
    EndLoss d same p ↔ layer d p := by
  rw [by_max hm]
  simp [EndLoss,Candidate,Maximal,hs]

theorem empty_gap (hm : 0 < m) (same : Prop) (p : Tip m) :
    EndLoss 0 same p ↔ p = filled := by
  have h : Candidate 0 same (filled : Tip m) := ⟨full_valid hm,fun _ => rfl⟩
  constructor
  · exact fun hp => hp.2 _ h (le_all _)
  · rintro rfl
    exact ⟨h,fun q _ l => l.antisymm (le_all _)⟩

/-- Include the special starting point at gap zero. If a whole orbit
returns, its last maximal layer contains the full pair again. -/
theorem periodic (hm : 0 < m) :
    ∃ k, 0 < k ∧ ∀ (d : Nat) (same : Prop) (p : Tip m),
      EndLoss (k+d) same p ↔ EndLoss d same p := by
  obtain ⟨k,hk,h⟩ := repeats (seed_ok hm)
  refine ⟨k,hk,?_⟩
  intro d same p
  cases d with
  | zero =>
    rw [Nat.add_zero,empty_gap hm]
    have full : layer k (filled : Tip m) := by
      change (run (seed m) (k+0)).2 filled
      rw [h]
      rfl
    have htop : Candidate k same (filled : Tip m) :=
      ⟨((by_max hm _ _).mp full).1,fun _ => rfl⟩
    constructor
    · exact fun hp => hp.2 _ htop (le_all _)
    · rintro rfl
      exact ⟨htop,fun q _ l => l.antisymm (le_all _)⟩
  | succ d =>
    have eq : @eligible m (k+(d+1)) = eligible (d+1) := by
      rw [← Nat.add_assoc,eligible,eligible,orbit,orbit,h]
    simp only [EndLoss,Maximal,Candidate,eq]

end
end Rings
