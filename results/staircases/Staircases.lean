/- F. B. Lyudogovskiy's Conjecture 6.1, arXiv:2612.35794v1, page 6.
   Standalone proof. Lean 4.33.1 with Mathlib. Developed with OpenAI Codex.
   The companion package also audits the separate statement and proof. -/

-- Common
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open scoped Classical

/- The two sides are ordered. An occurrence of 2*i represents a left row
   of length i+1. An occurrence of 2*i+1 represents a right row of length
   i+1. Rows of equal length may repeat. Sorting the rows on each side in
   decreasing order gives exactly the two Ferrers diagrams. -/
namespace Stairs

abbrev Rows := Multiset ℕ

def lengthOf (i : ℕ) := i / 2 + 1
def size (x : Rows) := (x.map lengthOf).sum
def score (x : Rows) := x.dedup.card

/-- To add a square ending at row code i, replace the row two codes lower
    on the same side, or create a new row of length 1. -/
def old (i : ℕ) : Rows := if i < 2 then 0 else {i - 2}
def adds (x y : Rows) : Prop := ∃ i : ℕ, x + {i} = y + old i

/-- Two distinct pairs are one move apart iff deleting one corner from
    each produces the same pair. The common pair need not maximize score. -/
def adjacent (x y : Rows) : Prop := x ≠ y ∧ ∃ z, adds z x ∧ adds z y

abbrev Level (q r : ℕ) := {x : Rows // size x = q ∧ score x = r}

/-- Equation (2) of the paper, using its formula for the maximum score. -/
def top (q : ℕ) := Nat.sqrt (4*q + 1) - 1
abbrev Vertex (q : ℕ) := Level q (top q)

def Isomorphic (q q' : ℕ) : Prop :=
  ∃ f : Vertex q ≃ Vertex q', ∀ x y, adjacent x.val y.val ↔ adjacent (f x).val (f y).val

/-- Each undirected edge has two orientations. -/
noncomputable def edges (q : ℕ) : ℕ :=
  Nat.card {p : Vertex q × Vertex q // adjacent p.1.val p.2.val} / 2

end Stairs

-- Goal
open Stairs

/-- F. B. Lyudogovskiy, arXiv:2612.35794v1, Conjecture 6.1 (page 6).
    The differences are written as equalities with addition, so that
    truncated subtraction on naturals cannot obscure their direction. -/
def Conjecture61 : Prop :=
  (∀ h k l : ℕ, h + 2 ≤ k → h + 2 ≤ l → Isomorphic (k^2 + h) (l^2 + h)) ∧
  (∀ h k l : ℕ, h + 1 ≤ k → h + 1 ≤ l → Isomorphic (k*(k+1) + h) (l*(l+1) + h)) ∧
  (∀ h : ℕ, edges ((h+1)^2 + h) = edges ((h+2)^2 + h) + (2*h^2 + h + 1)) ∧
  (∀ h : ℕ, 1 ≤ h →
    edges (h*(h+1) + h) = edges ((h+1)*(h+2) + h) + (4*h^2 - 2*h + 2))

-- Rows
namespace Stairs

open Multiset
open scoped Classical

def core (x : Rows) := x.dedup
def copies (x : Rows) := x - core x

@[simp] theorem mem_core {i : ℕ} {x : Rows} : i ∈ core x ↔ i ∈ x := by
  simp [core]

theorem core_nd (x : Rows) : (core x).Nodup := nodup_dedup x

@[simp] theorem card_core (x : Rows) : (core x).card = score x := rfl

theorem parts (x : Rows) : core x + copies x = x := by
  rw [add_comm]; exact Multiset.sub_add_cancel (dedup_le _)

theorem parts_unique {D E : Rows} (hd : D.Nodup) (he : E ⊆ D) :
    core (D + E) = D ∧ copies (D + E) = E := by
  have h : core (D + E) = D := by
    apply le_antisymm
    · rw [Multiset.le_iff_subset (core_nd _)]
      intro i hi
      exact (mem_add.mp (mem_core.mp hi)).elim id (fun a => he a)
    · rw [Multiset.le_iff_subset hd]
      intro i hi
      exact mem_core.mpr (mem_add.mpr (.inl hi))
  refine ⟨h, ?_⟩
  have z := parts (D + E)
  rw [h] at z
  exact add_left_cancel z

theorem copies_sub (x : Rows) : copies x ⊆ core x := by
  intro i hi
  rw [mem_core]
  exact (parts x) ▸ (mem_add.mpr (Or.inr hi) : i ∈ core x + copies x)

@[simp] theorem size_zero : size 0 = 0 := rfl
@[simp] theorem size_one (i : ℕ) : size {i} = lengthOf i := by simp [size]
@[simp] theorem size_add (x y : Rows) : size (x+y) = size x + size y := by
  simp [size]

theorem size_parts (x : Rows) : size (core x) + size (copies x) = size x := by
  rw [← size_add, parts]

theorem card_le_size (x : Rows) : x.card ≤ size x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, card_add, card_singleton, size_add, size_one]
    unfold lengthOf
    omega

theorem size_eq_zero {x : Rows} (h : size x = 0) : x = 0 :=
  Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_size x).trans_eq h))

theorem size_mono {x y : Rows} (h : x ≤ y) : size x ≤ size y := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

theorem eq_of_sub_size {x y : Rows} (h : x ≤ y) (hne : size y ≤ size x) : x = y := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [size_add] at hne
  rw [size_eq_zero (x := z) (by omega), add_zero]

theorem piece_le {x : Rows} {i : ℕ} (h : i ∈ x) : lengthOf i ≤ size x := by
  rw [← size_one]; exact size_mono (singleton_le.mpr h)

theorem oldsize (i : ℕ) : size (old i) + 1 = lengthOf i := by
  unfold old
  split <;> simp only [size_zero,size_one,lengthOf] <;> omega

theorem size_adds {x y : Rows} (h : adds x y) : size y = size x + 1 := by
  obtain ⟨i,h⟩ := h
  have h' := congrArg size h
  rw [size_add, size_add, size_one] at h'
  have := oldsize i
  omega

theorem finite_level (q r : ℕ) : Finite (Level q r) := by
  let f : Level q r → (Fin (2*q+1) → Fin (q+1)) :=
    fun x i => ⟨x.val.count i.val, by
      have := (count_le_card i.val x.val).trans (card_le_size x.val)
      have := this.trans_eq x.property.1
      omega⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i < 2*q+1
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  have hx (a : Level q r) : i ∉ a.val := by
    intro hm
    have := (piece_le hm).trans_eq a.property.1
    unfold lengthOf at this
    omega
  rw [count_eq_zero_of_notMem (hx x), count_eq_zero_of_notMem (hx y)]

/-- The cost of the first n row codes, hence of the balanced staircases. -/
def floorCost (n : ℕ) := ∑ i ∈ Finset.range n, lengthOf i
theorem floor_succ (n) : floorCost (n+1) = floorCost n + lengthOf n :=
  Finset.sum_range_succ _ _

theorem floor_step (n) : floorCost (n+2) = floorCost n + n + 2 := by
  rw [floor_succ, floor_succ]
  unfold lengthOf
  omega

theorem floor_even (k) : floorCost (2*k) = k*(k+1) := by
  induction k with
  | zero => simp [floorCost]
  | succ k ih => rw [Nat.mul_succ, floor_step, ih]; ring

theorem floor_odd (k) : floorCost (2*k+1) = (k+1)^2 := by
  rw [floor_succ, floor_even, show lengthOf (2*k) = k+1 by unfold lengthOf; omega]
  ring

theorem floor_mono {r t : ℕ} (h : r ≤ t) : floorCost r ≤ floorCost t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [floor_succ]; omega

theorem floor_lower (s : Finset ℕ) : floorCost s.card ≤ ∑ i ∈ s, lengthOf i := by
  suffices ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n → floorCost n ≤ ∑ i ∈ t, lengthOf i from
    this _ s rfl
  intro n
  induction n with
  | zero => intros; simp [floorCost]
  | succ n ih =>
    intro t hc
    have hh : ∃ i ∈ t, n ≤ i := by
      by_contra! he
      have hx : t ⊆ Finset.range n := fun i h => Finset.mem_range.mpr (he i h)
      have := Finset.card_le_card hx
      rw [Finset.card_range] at this
      omega
    obtain ⟨i,hi,hn⟩ := hh
    have ht := ih (t.erase i) (by rw [Finset.card_erase_of_mem hi, hc]; omega)
    rw [floor_succ, ← Finset.sum_erase_add t lengthOf hi]
    exact Nat.add_le_add ht (by unfold lengthOf; omega)

theorem floor_nd {x : Rows} (h : x.Nodup) : floorCost x.card ≤ size x :=
  floor_lower ⟨x,h⟩

theorem floor_score (x : Rows) : floorCost (score x) ≤ size x :=
  (floor_nd (core_nd x)).trans (size_mono (dedup_le x))

theorem score_bound {x : Rows} {r : ℕ} (h : size x < floorCost (r+1)) :
    score x ≤ r := by
  by_contra! hx
  exact (not_le.mpr h) ((floor_mono hx).trans (floor_score x))

theorem missing {x : Rows} {i : ℕ} (h : i ∉ x) :
    floorCost (score x+1) ≤ size (core x) + lengthOf i := by
  have hh : ({i} + core x : Rows).Nodup := by
    rw [singleton_add, nodup_cons]
    exact ⟨mt mem_core.mp h, core_nd _⟩
  have t := floor_nd hh
  rw [card_add,card_singleton,card_core,Nat.add_comm 1 (score x),size_add,size_one] at t
  omega

end Stairs

-- Covers
namespace Stairs
open Multiset
open scoped Classical

/-- Height of a column, for either the left or right diagram. -/
def height (x : Rows) (i : ℕ) : ℕ :=
  x.countP (fun j => j % 2 = i % 2 ∧ i ≤ j)

@[simp] theorem height_add (x y : Rows) (i) :
    height (x+y) i = height x i + height y i := by simp [height]

theorem height_one (i j : ℕ) :
    height {j} i = if j % 2 = i % 2 ∧ i ≤ j then 1 else 0 := by
  unfold height
  change Multiset.countP _ (j ::ₘ 0) = _
  rw [countP_cons]
  simp

theorem height_step (i j : ℕ) :
    height {j} i = height (old j) i + if i = j then 1 else 0 := by
  rw [height_one]
  by_cases h : j < 2
  · have hz : height 0 i = 0 := rfl
    rw [old, if_pos h, hz]
    split_ifs <;> omega
  · rw [old, if_neg h, height_one]
    split_ifs <;> omega

theorem height_adds {x y : Rows} {j : ℕ} (e : x + {j} = y + old j) (i : ℕ) :
    height y i = height x i + if i = j then 1 else 0 := by
  have t := congrArg (fun p => height p i) e
  simp only [height_add, height_step] at t
  omega

/-- Two different upper diagrams determine their common lower diagram. -/
theorem bottom_unique {x y a b : Rows} (hne : x ≠ y) (ha : adds a x) (ha' : adds a y)
    (hb : adds b x) (hb' : adds b y) : a = b := by
  obtain ⟨i,ei⟩ := ha
  obtain ⟨j,ej⟩ := ha'
  obtain ⟨k,ek⟩ := hb
  obtain ⟨l,el⟩ := hb'
  have hij : i ≠ j := by
    rintro rfl
    exact hne (add_right_cancel (ei.symm.trans ej))
  have eik : i = k := by
    have t1 := height_adds ei i
    have t2 := height_adds ej i
    have t3 := height_adds ek i
    have t4 := height_adds el i
    by_contra hik
    rw [if_pos rfl] at t1
    rw [if_neg hij] at t2
    rw [if_neg hik] at t3
    have : height b i ≤ height y i := by rw [t4]; omega
    omega
  subst k
  exact add_right_cancel (ei.trans ek.symm)

theorem core_bound {x y : Rows} {i : ℕ} (e : x + {i} = y + old i) :
    core y ≤ core x + {i} := by
  rw [Multiset.le_iff_subset (core_nd _)]
  intro j hj
  have h : j ∈ y + old i := mem_add.mpr (.inl (mem_core.mp hj))
  rw [← e] at h
  simpa using h

theorem score_adds {x y : Rows} (e : adds x y) : score y ≤ score x + 1 := by
  obtain ⟨i,h⟩ := e
  simpa only [card_core, card_add, card_singleton] using card_le_card (core_bound h)

theorem new_row {x y : Rows} {i : ℕ} (e : x + {i} = y + old i)
    (h : score y = score x + 1) :
    core y = core x + {i} ∧ copies x = copies y + old i := by
  have t := eq_of_le_of_card_le (core_bound e) (by simp [h])
  refine ⟨t, ?_⟩
  apply add_left_cancel (a := core y)
  calc
    _ = core x + copies x + {i} := by rw [t]; ac_rfl
    _ = _ := by rw [parts, e, ← add_assoc, parts]

theorem preserved {x y : Rows} {i : ℕ} (e : x + {i} = y + old i)
    (h : score y = score x) :
    (core x = core y ∧ copies x + {i} = copies y + old i) ∨
    (copies x = copies y ∧ core x + {i} = core y + old i ∧ 2 ≤ i) := by
  by_cases he : core x = core y
  · left
    refine ⟨he, ?_⟩
    apply add_left_cancel (a := core x)
    rw [← add_assoc, ← add_assoc, parts, he, parts, e]
  right
  have hx : ¬core x ≤ core y :=
    fun hl => he (eq_of_le_of_card_le hl (by simp [h]))
  rw [Multiset.le_iff_subset (core_nd _)] at hx
  have hy : ∃ j, j ∈ core x ∧ j ∉ core y := by
    by_contra! bad
    exact hx (fun {_} t => bad _ t)
  obtain ⟨j,hj,hjy⟩ := hy
  have hjold : j ∈ old i := by
    have hj1 : j ∈ x + {i} := mem_add.mpr (.inl (mem_core.mp hj))
    rw [e] at hj1
    exact (mem_add.mp hj1).resolve_left (mt mem_core.mpr hjy)
  have hi : 2 ≤ i := by
    by_contra! t
    simp [old,t] at hjold
  have ho : old i = {j} := by
    unfold old at hjold ⊢
    rw [if_neg (by omega)] at hjold ⊢
    rw [mem_singleton] at hjold
    rw [hjold]
  have z : core y + old i = core x + {i} := by
    rw [ho]
    apply eq_of_le_of_card_le _ (by simp [h])
    rw [Multiset.le_iff_subset]
    · intro n hn
      rcases mem_add.mp hn with hn|hn
      · exact Multiset.subset_of_le (core_bound e) hn
      · rw [mem_singleton] at hn
        exact mem_add.mpr (.inl (hn.symm ▸ hj))
    · rw [add_comm, singleton_add, nodup_cons]
      exact ⟨hjy, core_nd _⟩
  refine ⟨?_, z.symm, hi⟩
  apply add_left_cancel (a := core y + old i)
  calc
    _ = core x + copies x + {i} := by rw [z]; ac_rfl
    _ = core y + copies y + old i := by rw [parts, parts, e]
    _ = _ := by ac_rfl

theorem assemble_core {x y : Rows} (h : adds (core x) (core y))
    (he : copies x = copies y) : adds x y := by
  obtain ⟨i,h⟩ := h
  refine ⟨i, ?_⟩
  calc
    x + {i} = core x + {i} + copies x := by rw [add_right_comm, parts]
    _ = core y + old i + copies y := by rw [h, he]
    _ = y + old i := by rw [add_right_comm, parts]

theorem assemble_copies {x y : Rows} (h : adds (copies x) (copies y))
    (he : core x = core y) : adds x y := by
  obtain ⟨i,h⟩ := h
  refine ⟨i, ?_⟩
  calc
    x + {i} = core x + (copies x + {i}) := by rw [← add_assoc, parts]
    _ = core y + (copies y + old i) := by rw [h, he]
    _ = y + old i := by rw [← add_assoc, parts]

end Stairs

-- Growth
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

-- Stable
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

-- Boundary
namespace Stairs
open Multiset
open scoped Classical

def Minimal (n : ℕ) (s : Finset ℕ) :=
  s.card = n ∧ size s.val = floorCost n

def Apart (s : Finset ℕ) (i j : ℕ) :=
  i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ i+2 ≠ j ∧ j+2 ≠ i

def cut (s : Finset ℕ) (i : ℕ) := (s.erase i).val + old i

theorem cheaper {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∉ s) : lengthOf i ≤ lengthOf j := by
  have ha := floor_lower (insert j (s.erase i))
  have hz : j ∉ s.erase i := by simp [hj]
  have hp := Finset.card_pos.mpr ⟨i,hi⟩
  rw [Finset.card_insert_of_notMem hz, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel hp, hs.1, Finset.sum_insert hz] at ha
  have hv : ∑ l ∈ s, lengthOf l = floorCost n := hs.2
  have ht := s.add_sum_erase lengthOf hi
  omega

theorem closed_below {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i : ℕ}
    (hi : i ∈ s) {j} (hj : j ∈ old i) : j ∈ s := by
  by_contra h
  have hl := cheaper hs hi h
  have ht := piece_le hj
  have := oldsize i
  omega

theorem cut_eq {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (s.erase i).val + {i} = s.val := by
  rw [add_comm, singleton_add]
  have eq : Finset.cons i (s.erase i) (Finset.notMem_erase _ _) = s := by
    ext j; simp; grind
  exact congrArg Finset.val eq

theorem cut_step {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    cut s i + {i} = s.val + old i := by
  rw [cut,add_right_comm,cut_eq hi]

theorem cut_core {n : ℕ} {s : Finset ℕ} (h : Minimal n s) {i : ℕ}
    (hi : i ∈ s) : core (cut s i) = (s.erase i).val := by
  apply (parts_unique (s.erase i).nodup _).1
  intro j hj
  have he : j ≠ i := by
    unfold old at hj
    split_ifs at hj <;> simp at hj
    omega
  exact Finset.mem_erase.mpr ⟨he,closed_below h hi hj⟩

theorem old_le {i j : ℕ} {z : Rows} (h : i ≠ j) (hi : old i ≤ z) (hj : old j ≤ z) :
    old i + old j ≤ z := by
  by_cases a : i < 2
  · simpa [old,a] using hj
  by_cases b : j < 2
  · simpa [old,b] using hi
  have ha : old i = {i-2} := if_neg a
  have hb : old j = {j-2} := if_neg b
  rw [ha] at hi ⊢
  rw [hb] at hj ⊢
  rw [Multiset.le_iff_subset]
  · intro x hx
    exact (mem_add.mp hx).elim (fun hm => Multiset.subset_of_le hi hm)
      (fun hm => Multiset.subset_of_le hj hm)
  · rw [singleton_add,nodup_cons]
    exact ⟨by simp; omega, by simp⟩

theorem nd_plus {a : Rows} {i : ℕ} (h : (a + {i}).Nodup) : i ∉ a := by
  rw [add_comm, singleton_add, nodup_cons] at h
  exact h.1

/-- The union of an exceptional edge is a pair of balanced staircases.
    Each endpoint is obtained by taking a different corner away. -/
theorem union_of_exception {x y : Rows} (hx : Room x) (heq : score x = score y)
    (he : exceptional x y) :
    size x + 1 = floorCost (score x+1) ∧
    ∃ s i j, Minimal (score x+1) s ∧ Apart s i j ∧ x = cut s i ∧ y = cut s j := by
  obtain ⟨hne,z,⟨j,ej⟩,⟨i,ei⟩,hz⟩ := he
  have hij : i ≠ j := by
    rintro rfl
    exact hne (add_right_cancel (ej.symm.trans ei))
  obtain ⟨dx,ex⟩ := new_row ej hz.symm
  obtain ⟨dy,ey⟩ := new_row ei (heq.symm.trans hz.symm)
  have hi : i ∉ core z := nd_plus (dy ▸ core_nd y)
  have hj : j ∉ core z := nd_plus (dx ▸ core_nd x)
  have ni : old i ≤ copies z := by rw [ey]; exact le_add_left _ _
  have nj : old j ≤ copies z := by rw [ex]; exact le_add_left _ _
  have slim := old_le hij ni nj
  let u := core z + {i} + {j}
  have hu : u.Nodup := by
    unfold u
    rw [add_comm _ ({j} : Rows),singleton_add,nodup_cons]
    exact ⟨by simp [hj, Ne.symm hij],dy ▸ core_nd y⟩
  have hc : u.card = score x + 1 := by simp only [u,card_add,card_core,card_singleton,hz]
  have su : size u = size (core z) + size (old i + old j) + 2 := by
    simp only [u,size_add,size_one]
    have := oldsize i
    have := oldsize j
    omega
  have hs := size_parts z
  have hb := size_adds (x := z) (y := x) ⟨j,ej⟩
  have low := floor_nd hu
  rw [hc] at low
  have upper := size_mono slim
  unfold Room at hx
  have hmin : size u = floorCost (score x+1) := by omega
  have hclean : old i + old j = copies z := eq_of_sub_size slim (by omega)
  have es : copies x = old i := add_right_cancel (ex.symm.trans hclean.symm)
  have et : copies y = old j := by
    apply add_right_cancel (b := old i)
    rw [← ey,← hclean, add_comm]
  let s : Finset ℕ := ⟨u,hu⟩
  have si : i ∈ s := by change i ∈ u; simp [u]
  have sj : j ∈ s := by change j ∈ u; simp [u]
  have sep : Apart s i j := by
    refine ⟨si,sj,hij,?_,?_⟩
    · intro hh
      have t : i ∈ old j := by rw [← hh]; simp [old]
      exact hi (copies_sub z (Multiset.subset_of_le nj t))
    · intro hh
      have t : j ∈ old i := by rw [← hh]; simp [old]
      exact hj (copies_sub z (Multiset.subset_of_le ni t))
  refine ⟨by omega, s,i,j,⟨hc,hmin⟩,sep,?_,?_⟩
  · have hdx : core x = (s.erase i).val := by
      apply add_right_cancel (b := ({i} : Rows))
      rw [cut_eq si,dx]
      change _ = core z + {i} + {j}
      rw [add_right_comm]
    rw [cut,← hdx,← es,parts]
  · have hdy : core y = (s.erase j).val := by
      apply add_right_cancel (b := ({j} : Rows))
      rw [cut_eq sj,dy]
    rw [cut,← hdy,← et,parts]

theorem interior_regular {x y : Rows} (hx : Interior x) (heq : score x = score y) :
    adjacent x y ↔ regular x y := by
  rw [split_edge hx.room]
  have h : ¬ exceptional x y := fun e =>
    (Nat.ne_of_lt hx) (union_of_exception hx.room heq e).1
  simp [h]

end Stairs

-- Shapes
namespace Stairs
open Finset
open scoped Classical

theorem min_range (n : ℕ) : Minimal n (range n) :=
  ⟨card_range n, rfl⟩

theorem large_mem {s : Finset ℕ} {n : ℕ} (h : n < s.card) :
    ∃ i ∈ s, n ≤ i := by
  by_contra! hh
  have ht : s ⊆ range n := fun i hi => mem_range.mpr (hh i hi)
  have hc := card_le_card ht
  rw [card_range] at hc
  omega

theorem first_two {s : Finset ℕ} {n : ℕ} (h : Minimal n s) (hn : 2 ≤ n) :
    range 2 ⊆ s := by
  intro i hi
  by_contra hh
  have ht : s ⊆ range 2 := by
    intro j hj
    have hb := cheaper h hj hh
    rw [mem_range] at hi ⊢
    unfold lengthOf at hb
    omega
  have eq := Finset.eq_of_subset_of_card_le ht (by rw [card_range,h.1]; exact hn)
  exact hh (eq.symm ▸ hi)

def listsAll (n : ℕ) (c : Finset (Finset ℕ)) : Prop := ∀ s, s ∈ c ↔ Minimal n s

theorem lists_even (k : ℕ) : listsAll (2*k) {range (2*k)} := by
  intro s
  rw [mem_singleton]
  constructor
  · rintro rfl; exact min_range _
  intro hs
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_range,hs.1])
  intro i hi
  rw [mem_range]
  by_contra! big
  have ht : range (2*k) ⊆ s := by
    intro j hj
    by_contra hm
    have hb := cheaper hs hi hm
    rw [mem_range] at hj
    unfold lengthOf at hb
    omega
  have eq := Finset.eq_of_subset_of_card_le ht (by rw [card_range,hs.1])
  have := mem_range.mp (show i ∈ range (2*k) from eq.symm ▸ hi)
  omega

def oddChoices (k : ℕ) : Finset (Finset ℕ) :=
  {range (2*k+1),insert (2*k+1) (range (2*k))}

theorem odd_count (k : ℕ) : (oddChoices k).card = 2 := by
  have hn : range (2*k+1) ≠ insert (2*k+1) (range (2*k)) := by
    intro h
    have t : 2*k+1 ∈ range (2*k+1) := by rw [h]; exact mem_insert_self _ _
    exact notMem_range_self t
  simp [oddChoices, hn]

theorem lists_odd (k : ℕ) : listsAll (2*k+1) (oddChoices k) := by
  intro s
  rw [oddChoices, mem_insert, mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact min_range _
    · have hz : 2*k+1 ∉ range (2*k) := by simp
      constructor
      · rw [card_insert_of_notMem hz, card_range]
      · change (∑ i ∈ insert (2*k+1) (range (2*k)), lengthOf i) = _
        rw [sum_insert hz, floor_succ, ← show floorCost (2*k) = ∑ i ∈ range (2*k), lengthOf i from rfl]
        unfold lengthOf
        omega
  intro hs
  obtain ⟨i,hi,hi'⟩ := large_mem (s := s) (n := 2*k) (by rw [hs.1];omega)
  have ht : range (2*k) ⊆ s := by
    intro j hj
    by_contra hm
    have hb := cheaper hs hi hm
    rw [mem_range] at hj
    unfold lengthOf at hb
    omega
  have hu : s = insert i (range (2*k)) := by
    symm
    apply Finset.eq_of_subset_of_card_le (insert_subset hi ht)
    rw [hs.1,card_insert_of_notMem (by simp;omega),card_range]
  by_cases he : i = 2*k
  · left
    rw [hu,he,range_add_one]
  right
  have hm : 2*k ∉ s := by rw [hu]; simp [Ne.symm he]
  have hb := cheaper hs hi hm
  unfold lengthOf at hb
  have eq : i = 2*k+1 := by omega
  rw [hu,eq]

end Stairs

-- Corners
namespace Stairs
open Multiset
open scoped Classical

theorem cut_vertex {q r i : ℕ} {s : Finset ℕ} (h : Minimal (r+1) s)
    (hi : i ∈ s) (he : q+1 = floorCost (r+1)) :
    size (cut s i) = q ∧ score (cut s i) = r := by
  constructor
  · have t := size_adds (x := cut s i) (y := s.val) ⟨i,cut_step hi⟩
    rw [h.2] at t
    omega
  · rw [← card_core,cut_core h hi,Finset.card_val, Finset.card_erase_of_mem hi,h.1]
    omega

theorem cut_ne {s : Finset ℕ} {i j : ℕ} (h : Apart s i j) : cut s i ≠ cut s j := by
  obtain ⟨hi,hj,hij,_⟩ := h
  have e := height_adds (cut_step hi) i
  have f := height_adds (cut_step hj) i
  rw [if_pos rfl] at e
  rw [if_neg hij] at f
  intro he
  rw [he] at e
  omega

theorem cut_unique_aux {s t : Finset ℕ} {i j a b : ℕ} (h : Apart s i j)
    (k : Apart t a b) (h1 : cut s i = cut t a) (h2 : cut s j = cut t b) : i = a := by
  obtain ⟨hi,hj,hij,_⟩ := h
  obtain ⟨ha,hb,_⟩ := k
  have hu := height_adds (cut_step hi) i
  have hv := height_adds (cut_step hj) i
  have hw := height_adds (cut_step ha) i
  have hz := height_adds (cut_step hb) i
  by_contra hne
  rw [h1,if_pos rfl] at hu
  rw [h2,if_neg hij] at hv
  rw [if_neg hne] at hw
  have : height (cut t b) i ≤ height t.val i := by rw [hz]; omega
  omega

theorem Apart.symm {s : Finset ℕ} {i j} (h : Apart s i j) : Apart s j i := by
  obtain ⟨hi,hj,hij,h1,h2⟩ := h
  exact ⟨hj,hi,Ne.symm hij,h2,h1⟩

theorem cut_unique {s t : Finset ℕ} {i j a b : ℕ} (h : Apart s i j)
    (k : Apart t a b) (h1 : cut s i = cut t a) (h2 : cut s j = cut t b) :
    s = t ∧ i = a ∧ j = b := by
  have ha := cut_unique_aux h k h1 h2
  have hb := cut_unique_aux h.symm k.symm h2 h1
  refine ⟨?_, ha,hb⟩
  subst a
  have e := cut_step h.1
  rw [h1,cut_step k.1] at e
  exact Finset.val_inj.mp (add_right_cancel e.symm)

theorem old_in_rest {s : Finset ℕ} {n i j : ℕ} (hs : Minimal n s)
    (h : Apart s i j) : old i ⊆ ((s.erase i).erase j).val := by
  intro k hk
  have hkm := closed_below hs h.1 hk
  have hkj := h.2.2.2.2
  have hk2 : k+2 = i := by
    unfold old at hk
    split_ifs at hk <;> simp at hk
    omega
  exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hkm⟩⟩

/-- Conversely, each ordered pair of nonconsecutive tips of a cheapest union
    gives precisely one oriented exceptional edge. -/
theorem exception_of_union {s : Finset ℕ} {n i j : ℕ} (hs : Minimal n s)
    (h : Apart s i j) : exceptional (cut s i) (cut s j) := by
  let d := (s.erase i).erase j
  have h1 : d.val + {j} = (s.erase i).val :=
    cut_eq (Finset.mem_erase.mpr ⟨Ne.symm h.2.2.1,h.2.1⟩)
  have h2 : d.val + {i} = (s.erase j).val := by
    unfold d
    rw [Finset.erase_right_comm]
    exact cut_eq (Finset.mem_erase.mpr ⟨h.2.2.1,h.1⟩)
  have h3 : old i + old j ⊆ d.val := by
    intro k hk
    rcases mem_add.mp hk with hk|hk
    · exact old_in_rest hs h hk
    · unfold d
      rw [Finset.erase_right_comm]
      exact old_in_rest hs h.symm hk
  let z := d.val + (old i + old j)
  refine ⟨cut_ne h,z,⟨j,?_⟩,⟨i,?_⟩,?_⟩
  · unfold z cut
    rw [← h1]
    ac_rfl
  · unfold z cut
    rw [← h2]
    ac_rfl
  · rw [← card_core z, ← card_core (cut s i), cut_core hs h.1, ← h1, card_add, card_singleton]
    have hz : core z = d.val := (parts_unique d.nodup h3).1
    rw [hz]

end Stairs

-- Pairs
namespace Stairs
open Finset
open scoped Classical

/-- The oriented pairs of corners, omitting equal and consecutive ones. -/
noncomputable def pairs (s : Finset ℕ) :=
  (s ×ˢ s).filter (fun p => Apart s p.1 p.2)

theorem mem_pairs {s : Finset ℕ} {i j : ℕ} : (i,j) ∈ pairs s ↔ Apart s i j := by
  simp only [pairs, mem_filter,mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩, h⟩⟩

theorem below2 {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i : ℕ} (hi : i ∈ s)
    (h2 : 2 ≤ i) : i - 2 ∈ s := by
  exact closed_below hs hi (by simp [old, not_lt.mpr h2])

theorem pairs_count {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) (hn : 2 ≤ n) :
    (pairs s).card + (n + (n-2) + (n-2)) = n*n := by
  let t := s \ range 2
  let diag := s.image (fun i => (i,i))
  let fwd := t.image (fun i => (i,i-2))
  let rev := t.image (fun i => (i-2,i))
  have hd : diag.card = n := by
    unfold diag
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),hs.1]
  have ht : t.card = n-2 := by
    rw [show t = s \ range 2 from rfl,card_sdiff_of_subset (first_two hs hn),hs.1,card_range]
  have hf : fwd.card = n-2 := by
    unfold fwd
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),ht]
  have hr : rev.card = n-2 := by
    unfold rev
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.snd e),ht]
  have md (i j : ℕ) : (i,j) ∈ diag ↔ i ∈ s ∧ i = j := by simp [diag]; grind
  have mf (i j : ℕ) : (i,j) ∈ fwd ↔ i ∈ s ∧ j+2 = i := by
    simp [fwd,t]
    grind
  have mr (i j : ℕ) : (i,j) ∈ rev ↔ j ∈ s ∧ i+2 = j := by
    simp [rev,t]
    grind
  have d1 : Disjoint diag fwd := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [md] at h1
    rw [mf] at h2
    grind
  have d2 : Disjoint (diag ∪ fwd) rev := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [mem_union,md,mf] at h1
    rw [mr] at h2
    grind
  have d3 : Disjoint (pairs s) (diag ∪ fwd ∪ rev) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [mem_pairs,Apart] at h1
    rw [mem_union,mem_union,md,mf,mr] at h2
    grind
  have eq : pairs s ∪ (diag ∪ fwd ∪ rev) = s ×ˢ s := by
    ext ⟨i,j⟩
    rw [mem_union,mem_pairs,Apart,mem_union,mem_union,md,mf,mr,mem_product]
    have a : i ∈ s → j+2 = i → j ∈ s := by
      rintro hi rfl
      simpa using (below2 hs hi (by omega))
    have b : j ∈ s → i+2 = j → i ∈ s := by
      rintro hj rfl
      simpa using (below2 hs hj (by omega))
    grind
  have hc := congrArg Finset.card eq
  rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1,
    hd,hf,hr,card_product,hs.1] at hc
  exact hc

end Stairs

-- Count
namespace Stairs
open Finset
open scoped Classical

abbrev Arcs (q r : ℕ) (P : Rows → Rows → Prop) :=
  {p : Level q r × Level q r // P p.1.val p.2.val}

abbrev Choices (c : Finset (Finset ℕ)) := Σ s : c, ↥(pairs s.val)

/-- For each union, count the ordered pairs of corners it contributes. -/
theorem card_choices {n d : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll n c)
    (hn : 2 ≤ n) (hd : d + (n + (n-2) + (n-2)) = n*n) :
    Nat.card (Choices c) = c.card*d := by
  unfold Choices
  rw [Nat.card_sigma]
  have t (s : c) : Nat.card ↥(pairs s.val) = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.add_right_cancel ((pairs_count ((hc s.val).mp s.property) hn).trans hd.symm)
  simp_rw [t]
  rw [sum_const,card_univ,Fintype.card_coe]
  exact Nat.nsmul_eq_mul _ _

noncomputable def makeArc {q r : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) (u : Choices c) : Arcs q r exceptional := by
  let s := u.1.val
  let i := u.2.val.1
  let j := u.2.val.2
  have hm : Minimal (r+1) s := (hc s).mp u.1.property
  have hp : Apart s i j := mem_pairs.mp u.2.property
  exact ⟨(⟨cut s i, cut_vertex hm hp.1 h⟩, ⟨cut s j,cut_vertex hm hp.2.1 h⟩),
    exception_of_union hm hp⟩

theorem arc_bijection {q r : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) : Function.Bijective (makeArc hc h) := by
  constructor
  · rintro ⟨⟨s,hs⟩,⟨⟨i,j⟩,hij⟩⟩ ⟨⟨t,ht⟩,⟨⟨a,b⟩,hab⟩⟩ e
    have h1 : cut s i = cut t a := congrArg (fun x => x.val.1.val) e
    have h2 : cut s j = cut t b := congrArg (fun x => x.val.2.val) e
    obtain ⟨rfl,rfl,rfl⟩ := cut_unique (mem_pairs.mp hij) (mem_pairs.mp hab) h1 h2
    rfl
  · rintro ⟨⟨x,y⟩,he⟩
    have hx := room_level (show q < floorCost (r+1) by omega) x
    obtain ⟨s,i,j,hm,hp,h1,h2⟩ := (union_of_exception hx
      (x.property.2.trans y.property.2.symm) he).2
    rw [x.property.2] at hm
    refine ⟨⟨⟨s,(hc s).mpr hm⟩,⟨(i,j),mem_pairs.mpr hp⟩⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)

theorem card_exceptional {q r d : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) (hr : 1 ≤ r)
    (hd : d + (r+1 + (r+1-2) + (r+1-2)) = (r+1)*(r+1)) :
    Nat.card (Arcs q r exceptional) = c.card*d := by
  have eq := Nat.card_congr (Equiv.ofBijective _ (arc_bijection hc h))
  exact eq.symm.trans (card_choices hc (by omega) hd)

theorem regular_count {q r : ℕ} (hq : q < floorCost (r+1)) :
    Nat.card (Arcs q r regular) = Nat.card (Arcs (q+r+2) (r+2) adjacent) := by
  let f := growEquiv hq
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr f f) ?_
  rintro ⟨x,y⟩
  change regular x.val y.val ↔ adjacent (grow x.val) (grow y.val)
  have hr := room_level hq x
  have ht := room_level hq y
  have he := x.property.2.trans y.property.2.symm
  have hi : Interior (grow x.val) := by
    unfold Interior
    rw [size_grow,score_grow hr,x.property.1,x.property.2]
    exact shift_interior hq
  rw [interior_regular hi (by rw [score_grow hr,score_grow ht,he]),regular_grow hr ht he]

theorem split_count {q r : ℕ} (hq : q < floorCost (r+1)) :
    Nat.card (Arcs q r adjacent) =
    Nat.card (Arcs q r regular) + Nat.card (Arcs q r exceptional) := by
  let _ : Finite (Level q r) := finite_level q r
  let u : Set (Level q r × Level q r) := {p | regular p.1.val p.2.val}
  let v : Set (Level q r × Level q r) := {p | exceptional p.1.val p.2.val}
  have dis : Disjoint u v := Set.disjoint_left.mpr (fun _ h1 h2 => exclusive h1 h2)
  have eq : Arcs q r adjacent ≃ ↥(u ∪ v) :=
    Equiv.subtypeEquivRight fun p => split_edge (room_level hq p.1)
  have h := Nat.card_congr (eq.trans (Equiv.Set.union dis))
  rw [Nat.card_sum] at h
  exact h

/-- The general difference formula at the very last size before a new score. -/
theorem edge_step {q r e : ℕ} (h : q+1 = floorCost (r+1))
    (he : Nat.card (Arcs q r exceptional) = 2*e) :
    Nat.card (Arcs q r adjacent) / 2 =
      Nat.card (Arcs (q+r+2) (r+2) adjacent) / 2 + e := by
  have hq : q < floorCost (r+1) := by omega
  rw [split_count hq,regular_count hq,he]
  omega

end Stairs

-- Result
namespace Stairs
open Finset

theorem top_square {h k : ℕ} (hh : h < k) : top (k^2+h) = 2*k-1 := by
  unfold top
  have eq : Nat.sqrt (4*(k^2+h)+1) = 2*k := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt]
      nlinarith
    · rw [Nat.le_sqrt]
      nlinarith
  rw [eq]

theorem top_product {h k : ℕ} (hh : h ≤ k) : top (k*(k+1)+h) = 2*k := by
  unfold top
  have eq : Nat.sqrt (4*(k*(k+1)+h)+1) = 2*k+1 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt]
      nlinarith
    · rw [Nat.le_sqrt]
      nlinarith
  rw [eq]
  omega

theorem iso_step {q r : ℕ} (he : top q = r) (he' : top (q+r+2) = r+2)
    (hq : q + 1 < floorCost (r+1)) : Isomorphic q (q+r+2) := by
  unfold Isomorphic Vertex
  rw [he,he']
  have ht : q < floorCost (r+1) := by omega
  refine ⟨growEquiv ht,fun x y => ?_⟩
  rw [growEquiv_val,growEquiv_val]
  have hx : Interior x.val := by unfold Interior; rwa [x.property.1,x.property.2]
  have hy := room_level ht y
  have hxy := x.property.2.trans y.property.2.symm
  have hi : Interior (grow x.val) := by
    unfold Interior
    rw [size_grow,score_grow hx.room,x.property.1,x.property.2]
    exact shift_interior ht
  rw [interior_regular hx hxy,interior_regular hi
    (by rw [score_grow hx.room,score_grow hy,hxy]),regular_grow hx.room hy hxy]

theorem all_later (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ k, m ≤ k → Isomorphic (f k) (f (k+1))) (a b : ℕ)
    (ha : m ≤ a) (hb : m ≤ b) : Isomorphic (f a) (f b) := by
  have chain (k : ℕ) (hk : m ≤ k) : Isomorphic (f m) (f k) := by
    induction hk with
    | refl => exact ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
    | @step k hk ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨g,hg⟩ := h k hk
      exact ⟨e.trans g,fun x y => (he x y).trans (hg _ _)⟩
  obtain ⟨e,he⟩ := chain a ha
  obtain ⟨g,hg⟩ := chain b hb
  refine ⟨e.symm.trans g, fun x y => ?_⟩
  have h0 := he (e.symm x) (e.symm y)
  rw [e.apply_symm_apply,e.apply_symm_apply] at h0
  exact h0.symm.trans (hg _ _)

theorem iso_square (h k l : ℕ) (hk : h+2 ≤ k) (hl : h+2 ≤ l) :
    Isomorphic (k^2+h) (l^2+h) := by
  refine all_later (fun i => i^2+h) (h+2) ?_ k l hk hl
  intro i hi
  have step : (i+1)^2+h = (i^2+h)+(2*i-1)+2 := by
    rw [show (i+1)^2 = i^2+2*i+1 by ring]
    omega
  rw [step]
  apply iso_step (top_square (by omega))
  · rw [← step, top_square (by omega)]; omega
  · rw [show 2*i-1+1=2*i by omega,floor_even]
    nlinarith

theorem iso_product (h k l : ℕ) (hk : h+1 ≤ k) (hl : h+1 ≤ l) :
    Isomorphic (k*(k+1)+h) (l*(l+1)+h) := by
  refine all_later (fun i => i*(i+1)+h) (h+1) ?_ k l hk hl
  intro i hi
  have step : (i+1)*(i+1+1)+h = (i*(i+1)+h)+2*i+2 := by ring
  rw [step]
  apply iso_step (top_product (by omega))
  · rw [← step, top_product (by omega)]; omega
  · rw [floor_odd]
    nlinarith

theorem edge_transfer {q r e : ℕ} (he : top q = r) (he' : top (q+r+2) = r+2)
    (h : q+1 = floorCost (r+1)) (hc : Nat.card (Arcs q r exceptional) = 2*e) :
    edges q = edges (q+r+2) + e := by
  unfold edges Vertex
  rw [he,he']
  exact edge_step h hc

theorem edges_square (h : ℕ) :
    edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2+h+1) := by
  have step : (h+2)^2+h = ((h+1)^2+h)+(2*h+1)+2 := by ring
  have he : top ((h+1)^2+h) = 2*h+1 := by rw [top_square (by omega)]; omega
  have he' : top (((h+1)^2+h)+(2*h+1)+2) = 2*h+1+2 := by
    rw [← step,top_square (by omega)]; omega
  have hf : (h+1)^2+h+1 = floorCost (2*h+1+1) := by
    rw [show 2*h+1+1=2*(h+1) by omega, floor_even];ring
  rw [step]
  apply edge_transfer he he' hf
  have hs : listsAll (2*h+1+1) {range (2*(h+1))} := by
    rw [show 2*h+1+1=2*(h+1) by omega]; exact lists_even _
  have hd : 2*(2*h^2+h+1) + (2*h+1+1+(2*h+1+1-2)+(2*h+1+1-2)) =
      (2*h+1+1)*(2*h+1+1) := by
    rw [show 2*h+1+1-2=2*h by omega]; ring
  rw [card_exceptional hs hf (by omega) hd, card_singleton, one_mul]

theorem edges_product (h : ℕ) (hh : 1 ≤ h) :
    edges (h*(h+1)+h) = edges ((h+1)*(h+2)+h) + (4*h^2 - 2*h + 2) := by
  have step : (h+1)*(h+2)+h = (h*(h+1)+h)+2*h+2 := by ring
  have he := top_product (h := h) (k := h) le_rfl
  have he' : top ((h*(h+1)+h)+2*h+2) = 2*h+2 := by
    rw [← step, show h+2 = h+1+1 by omega,top_product (by omega)]; omega
  have hf : h*(h+1)+h+1 = floorCost (2*h+1) := by rw [floor_odd]; ring
  rw [step]
  apply edge_transfer he he' hf
  have hn : 2*h ≤ 4*h^2 := by nlinarith
  have hd : (4*h^2-2*h+2) + (2*h+1+(2*h+1-2)+(2*h+1-2)) =
      (2*h+1)*(2*h+1) := by
    have hp := Nat.sub_add_cancel hn
    have hq : 2*h+1-2+1=2*h := by omega
    nlinarith only [hp,hq]
  rw [card_exceptional (lists_odd h) hf (by omega) hd,odd_count]

/-- All four conclusions of Conjecture 6.1. -/
theorem result :
    (∀ h k l : ℕ, h+2 ≤ k → h+2 ≤ l → Isomorphic (k^2+h) (l^2+h)) ∧
    (∀ h k l : ℕ, h+1 ≤ k → h+1 ≤ l → Isomorphic (k*(k+1)+h) (l*(l+1)+h)) ∧
    (∀ h : ℕ, edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2+h+1)) ∧
    (∀ h : ℕ, 1 ≤ h → edges (h*(h+1)+h) = edges ((h+1)*(h+2)+h) + (4*h^2-2*h+2)) :=
  ⟨iso_square,iso_product,edges_square,edges_product⟩

#print axioms result
end Stairs

theorem CheckedConjecture61 : Conjecture61 := Stairs.result
#print axioms CheckedConjecture61
