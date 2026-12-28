import Rows
namespace Stairs
open Multiset
open scoped Classical

def Room (x : Rows) := size x < floorCost (score x + 1)
def Interior (x : Rows) := size x + 1 < floorCost (score x + 1)

theorem Interior.room {x : Rows} (h : Interior x) : Room x :=
  lt_trans (Nat.lt_succ_self _) h

def startRows : Rows := {0} + {1}
def shift (b : Rows) := b.map (·+2)
def raiseBase (b : Rows) := startRows + shift b
def grow (x : Rows) := raiseBase (core x) + copies x

theorem shift_inj : Function.Injective shift :=
  Multiset.map_injective (fun _ _ h => Nat.add_right_cancel h)

@[simp] theorem shift_add (x y : Rows) : shift (x+y) = shift x + shift y :=
  Multiset.map_add _ _ _
@[simp] theorem shift_one (i : ℕ) : shift {i} = {i+2} :=
  Multiset.map_singleton _ _
@[simp] theorem shift_mem (x : Rows) (i : ℕ) : i+2 ∈ shift x ↔ i ∈ x := by
  simp [shift, mem_map]
theorem shift_high {x : Rows} {i : ℕ} (h : i ∈ shift x) : 2 ≤ i := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  omega

theorem base_nd {b : Rows} (h : b.Nodup) : (raiseBase b).Nodup := by
  have h0 : 0 ∉ shift b := fun hm => by have := shift_high hm; omega
  have h1 : 1 ∉ shift b := fun hm => by have := shift_high hm; omega
  have hs : (shift b).Nodup := h.map (fun _ _ e => Nat.add_right_cancel e)
  rw [raiseBase,startRows,add_assoc,singleton_add,singleton_add,nodup_cons,nodup_cons]
  simp [h0,h1,hs]

theorem base_inj : Function.Injective raiseBase :=
  fun _ _ h => shift_inj (add_left_cancel h)

theorem card_raise (x) : (raiseBase x).card = x.card + 2 := by
  simp [raiseBase,startRows,shift]

theorem size_shift (x : Rows) : size (shift x) = size x + x.card := by
  induction x using Multiset.induction_on with
  | empty => simp [shift]
  | cons a s ih =>
    rw [← singleton_add, shift_add, shift_one, size_add, size_one, ih, size_add,
      size_one, card_add, card_singleton]
    unfold lengthOf; omega

theorem size_grow (x : Rows) : size (grow x) = size x + score x + 2 := by
  rw [grow, size_add, raiseBase, size_add, size_shift, card_core]
  have := size_parts x
  have hs : size startRows = 2 := rfl
  omega

theorem keep_copies {x : Rows} (h : Room x) : copies x ⊆ raiseBase (core x) := by
  intro i hi
  rw [raiseBase,mem_add]
  by_cases he : i < 2
  · left
    simp [startRows]; omega
  right
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt he)
  rw [shift_mem,mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  have hp := piece_le hi
  unfold lengthOf at this hp
  unfold Room at h
  omega

theorem grow_parts {x : Rows} (h : Room x) :
    core (grow x) = raiseBase (core x) ∧ copies (grow x) = copies x :=
  parts_unique (base_nd (core_nd x)) (keep_copies h)

theorem score_grow {x : Rows} (h : Room x) : score (grow x) = score x + 2 := by
  rw [← card_core, (grow_parts h).1, card_raise, card_core]

theorem grow_inj {x y : Rows} (hx : Room x) (hy : Room y) (e : grow x = grow y) :
    x = y := by
  have hd := congrArg core e
  have he := congrArg copies e
  rw [(grow_parts hx).1, (grow_parts hy).1] at hd
  rw [(grow_parts hx).2, (grow_parts hy).2] at he
  exact (parts x).symm.trans ((congrArg₂ (· + ·) (base_inj hd) he).trans (parts y))

theorem low_mem {x : Rows} (h : Interior x) {i : ℕ} (hi : i < 2) : i ∈ core x := by
  rw [mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  unfold lengthOf at this
  unfold Interior at h
  omega

theorem next_mem {x : Rows} (h : Interior x) {i : ℕ} (hi : i ∈ copies x) :
    i+2 ∈ core x := by
  rw [mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  have hp := piece_le hi
  unfold lengthOf at this hp
  unfold Interior at h
  omega

theorem unraise {b : Rows} (hb : b.Nodup) (h0 : 0 ∈ b) (h1 : 1 ∈ b) :
    ∃ d : Rows, d.Nodup ∧ raiseBase d = b := by
  obtain ⟨z, hz⟩ := exists_cons_of_mem h0
  rw [hz, mem_cons] at h1
  obtain ⟨v, hv⟩ := exists_cons_of_mem (h1.resolve_left (by decide))
  rw [hz,hv,nodup_cons,nodup_cons,mem_cons] at hb
  have high : ∀ i ∈ v, 2 ≤ i := by
    intro i hi
    have h0' : i ≠ 0 := by rintro rfl; exact hb.1 (Or.inr hi)
    have h1' : i ≠ 1 := by rintro rfl; exact hb.2.1 hi
    omega
  have eq : shift (v.map (·-2)) = v := by
    unfold shift
    rw [map_map]
    conv => rhs; rw [← Multiset.map_id v]
    apply Multiset.map_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (high _ hi)
  refine ⟨v.map (·-2), ?_, ?_⟩
  · have hn : (shift (v.map (·-2))).Nodup := eq.symm ▸ hb.2.2
    exact Multiset.Nodup.of_map _ hn
  · rw [raiseBase,eq,startRows,add_assoc,singleton_add,singleton_add,hz,hv]

theorem shrink_exists {y : Rows} {q r : ℕ} (h : Interior y)
    (hs : size y = q + r + 2) (ht : score y = r+2) :
    ∃ x, size x = q ∧ score x = r ∧ grow x = y := by
  obtain ⟨b,hb,eq⟩ := unraise (core_nd y) (low_mem h (by decide)) (low_mem h (by decide))
  have sub : copies y ⊆ b := by
    intro i hi
    have hh := next_mem h hi
    rw [← eq,raiseBase,mem_add] at hh
    exact (shift_mem _ _).mp (hh.resolve_left (by simp [startRows]))
  obtain ⟨hb',hc⟩ := parts_unique hb sub
  let x := b + copies y
  have gx : grow x = y := by
    unfold grow x
    rw [hb', hc, eq, parts]
  have sc : score x = r := by
    have he := card_raise b
    rw [eq, card_core, ht] at he
    rw [← card_core, show core x = b from hb']
    omega
  have sz := size_grow x
  rw [gx,hs,sc] at sz
  exact ⟨x, by omega, sc, gx⟩

end Stairs

