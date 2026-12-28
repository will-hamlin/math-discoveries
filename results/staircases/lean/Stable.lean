import Growth
import Covers

namespace Stairs
open Multiset
open scoped Classical

def exchange (a b : Rows) : Prop := ∃ j : ℕ, a + {j+2} = b + {j}

/-- Lengthening the base rows translates every exchange by one length. -/
theorem raise_exchange (a b : Rows) :
    exchange (raiseBase a) (raiseBase b) ↔ exchange a b := by
  unfold exchange raiseBase
  simp only [add_assoc, add_right_inj]
  constructor
  · rintro ⟨j,hj⟩
    have hh : j ∈ shift a + {j+2} := hj.symm ▸ mem_add.mpr (.inr (mem_singleton.mpr rfl))
    have hs : j ∈ shift a := (mem_add.mp hh).resolve_right (by simp)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (shift_high hs)
    refine ⟨i,shift_inj ?_⟩
    rw [shift_add,shift_add,shift_one,shift_one]
    exact hj
  · rintro ⟨i,hi⟩
    refine ⟨i+2,?_⟩
    have hh := congrArg shift hi
    rw [shift_add,shift_add,shift_one,shift_one] at hh
    exact hh

theorem adds_iff {x y : Rows} (h : score x = score y) :
    adds x y ↔ (core x = core y ∧ adds (copies x) (copies y)) ∨
    (copies x = copies y ∧ exchange (core x) (core y)) := by
  constructor
  · rintro ⟨i,hi⟩
    rcases preserved hi h.symm with ⟨h1,h2⟩|⟨h1,h2,h3⟩
    · exact .inl ⟨h1,i,h2⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h3
      exact .inr ⟨h1,j,by simpa [old] using h2⟩
  · rintro (⟨h1,h2⟩|⟨h1,j,h2⟩)
    · exact assemble_copies h2 h1
    · exact assemble_core ⟨j+2,by simpa [old] using h2⟩ h1

theorem grow_adds {x y : Rows} (hx : Room x) (hy : Room y) (he : score x = score y) :
    adds (grow x) (grow y) ↔ adds x y := by
  rw [adds_iff (by rw [score_grow hx,score_grow hy,he]), adds_iff he,
      (grow_parts hx).1, (grow_parts hy).1, (grow_parts hx).2, (grow_parts hy).2,
      raise_exchange, base_inj.eq_iff]

theorem room_level {q r : ℕ} (h : q < floorCost (r+1)) (x : Level q r) : Room x.val := by
  unfold Room; rwa [x.property.1,x.property.2]

theorem shift_interior {q r : ℕ} (h : q < floorCost (r+1)) :
    q + r + 2 + 1 < floorCost (r+2+1) := by
  rw [show r+2+1 = r+1+2 by omega, floor_step (r+1)]
  omega

def growVertex {q r : ℕ} (h : q < floorCost (r+1)) (x : Level q r) :
    Level (q+r+2) (r+2) :=
  ⟨grow x.val, by rw [size_grow,x.property.1,x.property.2],
    by rw [score_grow (room_level h x),x.property.2]⟩

noncomputable def growEquiv {q r : ℕ} (h : q < floorCost (r+1)) :
    Level q r ≃ Level (q+r+2) (r+2) := by
  refine Equiv.ofBijective (growVertex h) ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (grow_inj (room_level h x) (room_level h y) (congrArg Subtype.val he))
  · intro y
    have hi : Interior y.val := by
      unfold Interior; rw [y.property.1,y.property.2]; exact shift_interior h
    obtain ⟨x,hs,ht,he⟩ := shrink_exists hi y.property.1 y.property.2
    exact ⟨⟨x,hs,ht⟩,Subtype.ext he⟩

@[simp] theorem growEquiv_val {q r : ℕ} (h : q < floorCost (r+1)) (x : Level q r) :
    (growEquiv h x).val = grow x.val := rfl

/-- These are the edges whose common predecessor keeps the full score. -/
def regular (x y : Rows) : Prop :=
  x ≠ y ∧ ∃ z, adds z x ∧ adds z y ∧ score z = score x

def exceptional (x y : Rows) : Prop :=
  x ≠ y ∧ ∃ z, adds z x ∧ adds z y ∧ score z + 1 = score x

theorem split_edge {x y : Rows} (hx : Room x) :
    adjacent x y ↔ regular x y ∨ exceptional x y := by
  constructor
  · rintro ⟨hne,z,h1,h2⟩
    have hs := size_adds h1
    have ht := score_adds h1
    have hb : score z ≤ score x := score_bound (by unfold Room at hx; omega)
    rcases (show score z = score x ∨ score z+1 = score x by omega) with he|he
    · exact .inl ⟨hne,z,h1,h2,he⟩
    · exact .inr ⟨hne,z,h1,h2,he⟩
  · rintro (⟨hne,z,h1,h2,_⟩|⟨hne,z,h1,h2,_⟩) <;> exact ⟨hne,z,h1,h2⟩

theorem exclusive {x y : Rows} (hr : regular x y) (he : exceptional x y) : False := by
  obtain ⟨hne,a,ha,hb,ht⟩ := hr
  obtain ⟨_,b,hc,hd,hu⟩ := he
  have := congrArg score (bottom_unique hne ha hb hc hd)
  omega

theorem regular_grow {x y : Rows} (hx : Room x) (hy : Room y) (ht : score x = score y) :
    regular (grow x) (grow y) ↔ regular x y := by
  constructor
  · rintro ⟨hne,z,h1,h2,hz⟩
    have hs := size_adds h1
    rw [size_grow] at hs
    rw [score_grow hx] at hz
    have hpos : 0 < size x := by
      by_contra! bad
      have hx0 := size_eq_zero (Nat.eq_zero_of_le_zero bad)
      rw [hx0] at ht hs hz
      have he : score 0 = 0 := rfl
      rw [he] at hz
      have hh := floor_score z
      rw [hz] at hh
      have : floorCost (0+2) = 2 := rfl
      rw [size_zero,he] at hs
      omega
    have hi : Interior z := by
      unfold Interior
      rw [hz]
      have hh := shift_interior hx
      omega
    obtain ⟨a,ha,hb,hc⟩ := shrink_exists (q := size x - 1) (r := score x) hi (by omega) hz
    have hr : Room a := by unfold Room; rw [ha,hb]; unfold Room at hx; omega
    rw [← hc] at h1 h2
    exact ⟨fun he => hne (congrArg grow he),a,(grow_adds hr hx hb).mp h1,
      (grow_adds hr hy (hb.trans ht)).mp h2,hb⟩
  · rintro ⟨hne,z,h1,h2,hz⟩
    have hr : Room z := by
      have := size_adds h1
      unfold Room at hx ⊢
      rw [hz]
      omega
    exact ⟨fun he => hne (grow_inj hx hy he), grow z, (grow_adds hr hx hz).mpr h1,
      (grow_adds hr hy (hz.trans ht)).mpr h2, by rw [score_grow hr,score_grow hx,hz]⟩

end Stairs

