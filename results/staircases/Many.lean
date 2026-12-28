/- Growth and edge drops for any positive number of ordered Ferrers diagrams.
   A generalization of Lyudogovskiy's Conjecture 6.1, arXiv:2612.35794v1.
   Lean 4.33.1 with Mathlib. Developed with OpenAI Codex, December 2026. -/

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

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

/- A simple graph on the best ways to distribute q cells among d ordered
   Ferrers diagrams. A code i represents a row of length i/d + 1 on side
   i % d. Each side is recovered by sorting its rows, with repeats. -/
namespace Many

class Width where
  d : ℕ
  pos : 0 < d

variable [W : Width]

def gap : ℕ := W.d

theorem gap_pos : 0 < gap := W.pos

abbrev Rows := Multiset ℕ

def lengthOf (i : ℕ) := i / gap + 1
def size (x : Rows) := (x.map lengthOf).sum
def score (x : Rows) := x.dedup.card

/-- The first n codes give the n cheapest distinct rows. -/
def floorCost (n : ℕ) := ∑ i ∈ Finset.range n, lengthOf i

def old (i : ℕ) : Rows := if i < gap then 0 else {i - gap}
def adds (x y : Rows) : Prop := ∃ i : ℕ, x + {i} = y + old i

/-- Two different tuples are one transfer apart if deleting a corner
    from each gives the same tuple. -/
def adjacent (x y : Rows) : Prop := x ≠ y ∧ ∃ z, adds z x ∧ adds z y

abbrev Level (q r : ℕ) := {x : Rows // size x = q ∧ score x = r}

def AtTop (q r : ℕ) : Prop :=
  Nonempty (Level q r) ∧ ∀ x : Rows, size x = q → score x ≤ r

def Isomorphic (q r q' r' : ℕ) : Prop :=
  ∃ f : Level q r ≃ Level q' r', ∀ x y, adjacent x.val y.val ↔ adjacent (f x).val (f y).val

/-- Each undirected edge has two orientations. -/
noncomputable def edges (q r : ℕ) : ℕ :=
  Nat.card {p : Level q r × Level q r // adjacent p.1.val p.2.val} / 2

def jump (n : ℕ) : ℕ := gap.choose (n % gap) * (n.choose 2 - (n - gap))

def GrowthLaw : Prop :=
  (∀ q : ℕ, ∃ r, floorCost r ≤ q ∧ q < floorCost (r+1)) ∧
  ∀ q r : ℕ, floorCost r ≤ q → q < floorCost (r+1) →
    AtTop q r ∧ AtTop (q+r+gap) (r+gap) ∧
    (q+1 < floorCost (r+1) → Isomorphic q r (q+r+gap) (r+gap)) ∧
    (q+1 = floorCost (r+1) → edges q r = edges (q+r+gap) (r+gap) + jump (r+1))

end Many

def AnyNumberOfDiagrams : Prop :=
  ∀ d : ℕ, ∀ h : 0 < d, @Many.GrowthLaw ⟨d,h⟩

-- Rows
namespace Many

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

variable [W : Width]

theorem length_pos (i : ℕ) : 0 < lengthOf i := Nat.succ_pos _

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
    exact Nat.add_le_add (length_pos _) ih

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

theorem length_low {i : ℕ} (h : i < gap) : lengthOf i = 1 := by
  simp [lengthOf, Nat.div_eq_of_lt h]

theorem length_step (i) : lengthOf (i+gap) = lengthOf i + 1 := by
  simp [lengthOf, Nat.add_div_right i gap_pos]

theorem oldsize (i : ℕ) : size (old i) + 1 = lengthOf i := by
  by_cases h : i < gap
  · rw [old, if_pos h, size_zero, length_low h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
  simp [old, length_step]

theorem size_adds {x y : Rows} (h : adds x y) : size y = size x + 1 := by
  obtain ⟨i,h⟩ := h
  have h' := congrArg size h
  rw [size_add, size_add, size_one] at h'
  have := oldsize i
  omega

theorem finite_level (q r : ℕ) : Finite (Level q r) := by
  let f : Level q r → (Fin (q*gap) → Fin (q+1)) :=
    fun x i => ⟨x.val.count i.val, by
      have := (count_le_card i.val x.val).trans (card_le_size x.val)
      have := this.trans_eq x.property.1
      omega⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i < q*gap
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  have hx (a : Level q r) : i ∉ a.val := by
    intro hm
    have := (piece_le hm).trans_eq a.property.1
    unfold lengthOf at this
    exact hi ((Nat.div_lt_iff_lt_mul gap_pos).mp this)
  rw [count_eq_zero_of_notMem (hx x), count_eq_zero_of_notMem (hx y)]

theorem floor_succ (n) : floorCost (n+1) = floorCost n + lengthOf n :=
  Finset.sum_range_succ _ _

theorem floor_gap : floorCost gap = gap := by
  unfold floorCost
  calc
    _ = ∑ _i ∈ Finset.range gap, 1 := by
      apply Finset.sum_congr rfl
      exact fun _ h => length_low (Finset.mem_range.mp h)
    _ = _ := by simp

theorem floor_step (n) : floorCost (n+gap) = floorCost n + n + gap := by
  induction n with
  | zero => rw [zero_add,floor_gap]; simp [floorCost]
  | succ n ih =>
    rw [Nat.succ_add, floor_succ, ih, floor_succ, length_step]
    omega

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
    exact Nat.add_le_add ht (Nat.succ_le_succ (Nat.div_le_div_right hn))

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

theorem exists_window (q : ℕ) : ∃ r, floorCost r ≤ q ∧ q < floorCost (r+1) := by
  induction q with
  | zero =>
    refine ⟨0,by simp [floorCost],?_⟩
    rw [floor_succ, length_low gap_pos]; omega
  | succ q ih =>
    obtain ⟨r,hl,hu⟩ := ih
    by_cases he : q+1 < floorCost (r+1)
    · exact ⟨r,by omega,he⟩
    refine ⟨r+1,by omega,?_⟩
    rw [floor_succ (r+1)]
    have := length_pos (r+1)
    omega

theorem at_top {q r : ℕ} (hl : floorCost r ≤ q) (hu : q < floorCost (r+1)) :
    AtTop q r := by
  refine ⟨?_,fun x hx => score_bound (hx.symm ▸ hu)⟩
  let base := (Finset.range r).val
  let extra : Rows := Multiset.replicate (q - floorCost r) 0
  have sub : extra ⊆ base := by
    intro i hi
    obtain ⟨hn,rfl⟩ := Multiset.mem_replicate.mp hi
    change 0 ∈ Finset.range r
    rw [Finset.mem_range]
    by_contra! h
    have hr : r = 0 := by omega
    rw [hr] at hn
    rw [hr, floor_succ, length_low gap_pos] at hu
    omega
  refine ⟨⟨base + extra,?_,?_⟩⟩
  · have hb : size base = floorCost r := rfl
    have he : size extra = q - floorCost r := by
      simp [extra, size, length_low gap_pos]
    rw [size_add,hb,he,Nat.add_sub_of_le hl]
  · rw [← card_core,(parts_unique (Finset.range r).nodup sub).1, Finset.card_val,
      Finset.card_range]

end Many

-- Covers
namespace Many
variable [W : Width]
open Multiset
open scoped Classical

/-- Height of a column, for a specified diagram. -/
def height (x : Rows) (i : ℕ) : ℕ :=
  x.countP (fun j => j % gap = i % gap ∧ i ≤ j)

@[simp] theorem height_add (x y : Rows) (i) :
    height (x+y) i = height x i + height y i := by simp [height]

theorem height_one (i j : ℕ) :
    height {j} i = if j % gap = i % gap ∧ i ≤ j then 1 else 0 := by
  unfold height
  change Multiset.countP _ (j ::ₘ 0) = _
  rw [countP_cons]
  simp

theorem same_side {i j : ℕ} (hm : j % gap = i % gap) (h : i < j) :
    i + gap ≤ j := by
  have hi := Nat.div_add_mod i gap
  have hj := Nat.div_add_mod j gap
  have lt : i / gap < j / gap := by
    by_contra! hle
    have := Nat.mul_le_mul_left gap hle
    omega
  have t := Nat.mul_le_mul_left gap lt
  rw [Nat.mul_succ] at t
  omega

theorem height_step (i j : ℕ) :
    height {j} i = height (old j) i + if i = j then 1 else 0 := by
  rw [height_one]
  have hp := gap_pos
  by_cases h : j < gap
  · have hz : height 0 i = 0 := rfl
    have eq : j % gap = i % gap ∧ i ≤ j ↔ i = j := by
      constructor
      · rintro ⟨hm,hl⟩
        by_contra hn
        have := same_side hm (by omega)
        omega
      · rintro rfl
        exact ⟨rfl,le_rfl⟩
    rw [old, if_pos h, hz, if_congr eq rfl rfl, zero_add]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
  have le : (k+gap) % gap = i % gap → i < k+gap → i ≤ k := by
    intro he hl
    have := same_side he hl
    omega
  rw [old,if_neg h,Nat.add_sub_cancel,height_one]
  rw [Nat.add_mod_right] at le ⊢
  by_cases hi : i = k+gap
  · subst i
    simp [Nat.add_mod_right, ne_of_gt hp]
  split_ifs <;> grind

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
    (copies x = copies y ∧ core x + {i} = core y + old i ∧ gap ≤ i) := by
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
  have hi : gap ≤ i := by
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

end Many

-- Growth
namespace Many
variable [W : Width]
open Multiset
open scoped Classical

def Room (x : Rows) := size x < floorCost (score x + 1)
def Interior (x : Rows) := size x + 1 < floorCost (score x + 1)

theorem Interior.room {x : Rows} (h : Interior x) : Room x :=
  lt_trans (Nat.lt_succ_self _) h

def startRows : Rows := (Finset.range gap).val
def shift (b : Rows) := b.map (·+gap)
def raiseBase (b : Rows) := startRows + shift b
def grow (x : Rows) := raiseBase (core x) + copies x

theorem shift_inj : Function.Injective shift :=
  Multiset.map_injective (fun _ _ h => Nat.add_right_cancel h)

@[simp] theorem shift_add (x y : Rows) : shift (x+y) = shift x + shift y :=
  Multiset.map_add _ _ _
@[simp] theorem shift_one (i : ℕ) : shift {i} = {i+gap} :=
  Multiset.map_singleton _ _
@[simp] theorem shift_mem (x : Rows) (i : ℕ) : i+gap ∈ shift x ↔ i ∈ x := by
  simp [shift, mem_map]
theorem shift_high {x : Rows} {i : ℕ} (h : i ∈ shift x) : gap ≤ i := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  omega

theorem base_nd {b : Rows} (h : b.Nodup) : (raiseBase b).Nodup := by
  rw [raiseBase,nodup_add]
  refine ⟨(Finset.range gap).nodup, h.map (fun _ _ e => Nat.add_right_cancel e), ?_⟩
  rw [Multiset.disjoint_left]
  intro i hi hs
  exact (not_lt_of_ge (shift_high hs)) (Finset.mem_range.mp hi)

theorem base_inj : Function.Injective raiseBase :=
  fun _ _ h => shift_inj (add_left_cancel h)

theorem card_raise (x) : (raiseBase x).card = x.card + gap := by
  simp [raiseBase,startRows,shift,add_comm]

theorem size_shift (x : Rows) : size (shift x) = size x + x.card := by
  induction x using Multiset.induction_on with
  | empty => simp [shift]
  | cons a s ih =>
    rw [← singleton_add, shift_add, shift_one, size_add, size_one, ih, size_add,
      size_one, card_add, card_singleton]
    rw [length_step]; omega

theorem size_grow (x : Rows) : size (grow x) = size x + score x + gap := by
  rw [grow, size_add, raiseBase, size_add, size_shift, card_core]
  have := size_parts x
  have hs : size startRows = gap := floor_gap
  omega

theorem keep_copies {x : Rows} (h : Room x) : copies x ⊆ raiseBase (core x) := by
  intro i hi
  rw [raiseBase,mem_add]
  by_cases he : i < gap
  · left
    exact Finset.mem_range.mpr he
  right
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt he)
  rw [shift_mem,mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  have hp := piece_le hi
  rw [length_step] at hp
  unfold Room at h
  omega

theorem grow_parts {x : Rows} (h : Room x) :
    core (grow x) = raiseBase (core x) ∧ copies (grow x) = copies x :=
  parts_unique (base_nd (core_nd x)) (keep_copies h)

theorem score_grow {x : Rows} (h : Room x) : score (grow x) = score x + gap := by
  rw [← card_core, (grow_parts h).1, card_raise, card_core]

theorem grow_inj {x y : Rows} (hx : Room x) (hy : Room y) (e : grow x = grow y) :
    x = y := by
  have hd := congrArg core e
  have he := congrArg copies e
  rw [(grow_parts hx).1, (grow_parts hy).1] at hd
  rw [(grow_parts hx).2, (grow_parts hy).2] at he
  exact (parts x).symm.trans ((congrArg₂ (· + ·) (base_inj hd) he).trans (parts y))

theorem low_mem {x : Rows} (h : Interior x) {i : ℕ} (hi : i < gap) : i ∈ core x := by
  rw [mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  rw [length_low hi] at this
  unfold Interior at h
  omega

theorem next_mem {x : Rows} (h : Interior x) {i : ℕ} (hi : i ∈ copies x) :
    i+gap ∈ core x := by
  rw [mem_core]
  by_contra hm
  have := missing hm
  have hs := size_parts x
  have hp := piece_le hi
  rw [length_step] at this
  unfold Interior at h
  omega

theorem unraise {b : Rows} (hb : b.Nodup) (h : ∀ {i}, i < gap → i ∈ b) :
    ∃ d : Rows, d.Nodup ∧ raiseBase d = b := by
  have sub : startRows ≤ b := by
    rw [startRows, Multiset.le_iff_subset (Finset.range gap).nodup]
    exact fun {_} hi => h (Finset.mem_range.mp hi)
  obtain ⟨v,rfl⟩ := Multiset.le_iff_exists_add.mp sub
  rw [nodup_add, Multiset.disjoint_left] at hb
  have high : ∀ i ∈ v, gap ≤ i := by
    intro i hi
    by_contra! hm
    exact hb.2.2 (Finset.mem_range.mpr hm) hi
  have eq : shift (v.map (·-gap)) = v := by
    unfold shift
    rw [map_map]
    conv => rhs; rw [← Multiset.map_id v]
    apply Multiset.map_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (high _ hi)
  refine ⟨v.map (·-gap), ?_, ?_⟩
  · have hn : (shift (v.map (·-gap))).Nodup := eq.symm ▸ hb.2.1
    exact Multiset.Nodup.of_map _ hn
  · rw [raiseBase,eq]

theorem shrink_exists {y : Rows} {q r : ℕ} (h : Interior y)
    (hs : size y = q + r + gap) (ht : score y = r+gap) :
    ∃ x, size x = q ∧ score x = r ∧ grow x = y := by
  obtain ⟨b,hb,eq⟩ := unraise (core_nd y) (fun {_} => low_mem h)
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

end Many

-- Stable
namespace Many
variable [W : Width]
open Multiset
open scoped Classical

def exchange (a b : Rows) : Prop := ∃ j : ℕ, a + {j+gap} = b + {j}

/-- Lengthening the base rows translates every exchange by one length. -/
theorem raise_exchange (a b : Rows) :
    exchange (raiseBase a) (raiseBase b) ↔ exchange a b := by
  unfold exchange raiseBase
  simp only [add_assoc, add_right_inj]
  constructor
  · rintro ⟨j,hj⟩
    have hh : j ∈ shift a + {j+gap} := hj.symm ▸ mem_add.mpr (.inr (mem_singleton.mpr rfl))
    have hs : j ∈ shift a := (mem_add.mp hh).resolve_right (by simp [ne_of_gt gap_pos])
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (shift_high hs)
    refine ⟨i,shift_inj ?_⟩
    rw [shift_add,shift_add,shift_one,shift_one]
    exact hj
  · rintro ⟨i,hi⟩
    refine ⟨i+gap,?_⟩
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
    · exact assemble_core ⟨j+gap,by simpa [old] using h2⟩ h1

theorem grow_adds {x y : Rows} (hx : Room x) (hy : Room y) (he : score x = score y) :
    adds (grow x) (grow y) ↔ adds x y := by
  rw [adds_iff (by rw [score_grow hx,score_grow hy,he]), adds_iff he,
      (grow_parts hx).1, (grow_parts hy).1, (grow_parts hx).2, (grow_parts hy).2,
      raise_exchange, base_inj.eq_iff]

theorem room_level {q r : ℕ} (h : q < floorCost (r+1)) (x : Level q r) : Room x.val := by
  unfold Room; rwa [x.property.1,x.property.2]

theorem shift_interior {q r : ℕ} (h : q < floorCost (r+1)) :
    q + r + gap + 1 < floorCost (r+gap+1) := by
  rw [show r+gap+1 = r+1+gap by omega, floor_step (r+1)]
  omega

def growVertex {q r : ℕ} (h : q < floorCost (r+1)) (x : Level q r) :
    Level (q+r+gap) (r+gap) :=
  ⟨grow x.val, by rw [size_grow,x.property.1,x.property.2],
    by rw [score_grow (room_level h x),x.property.2]⟩

noncomputable def growEquiv {q r : ℕ} (h : q < floorCost (r+1)) :
    Level q r ≃ Level (q+r+gap) (r+gap) := by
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
      have : floorCost (0+gap) = gap := by rw [zero_add, floor_gap]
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

end Many

-- Boundary
namespace Many
variable [W : Width]
open Multiset
open scoped Classical

def Minimal (n : ℕ) (s : Finset ℕ) :=
  s.card = n ∧ size s.val = floorCost n

def Apart (s : Finset ℕ) (i j : ℕ) :=
  i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ i+gap ≠ j ∧ j+gap ≠ i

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

omit W in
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
    have := gap_pos
    unfold old at hj
    split_ifs at hj <;> simp at hj
    omega
  exact Finset.mem_erase.mpr ⟨he,closed_below h hi hj⟩

theorem old_le {i j : ℕ} {z : Rows} (h : i ≠ j) (hi : old i ≤ z) (hj : old j ≤ z) :
    old i + old j ≤ z := by
  by_cases a : i < gap
  · simpa [old,a] using hj
  by_cases b : j < gap
  · simpa [old,b] using hi
  have ha : old i = {i-gap} := if_neg a
  have hb : old j = {j-gap} := if_neg b
  rw [ha] at hi ⊢
  rw [hb] at hj ⊢
  rw [Multiset.le_iff_subset]
  · intro x hx
    exact (mem_add.mp hx).elim (fun hm => Multiset.subset_of_le hi hm)
      (fun hm => Multiset.subset_of_le hj hm)
  · rw [singleton_add,nodup_cons]
    exact ⟨by simp; omega, by simp⟩

omit W in
theorem nd_plus {a : Rows} {i : ℕ} (h : (a + {i}).Nodup) : i ∉ a := by
  rw [add_comm, singleton_add, nodup_cons] at h
  exact h.1

/-- The union of an exceptional edge is a tuple of balanced staircases.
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

end Many

-- Shapes
namespace Many
variable [W : Width]
open Finset
open scoped Classical

def listsAll (n : ℕ) (c : Finset (Finset ℕ)) : Prop := ∀ s, s ∈ c ↔ Minimal n s

/-- A cost minimizer contains every complete block before the cut. -/
theorem filled {s : Finset ℕ} {n a : ℕ} (h : Minimal n s) (ha : a*gap ≤ n) :
    range (a*gap) ⊆ s := by
  intro i hi
  by_contra hm
  have hh : s ⊆ range (a*gap) := by
    intro j hj
    have hl := cheaper h hj hm
    have hd := (Nat.div_lt_iff_lt_mul gap_pos).mpr (mem_range.mp hi)
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul gap_pos).mp
    exact lt_of_le_of_lt (Nat.le_of_succ_le_succ hl) hd
  have eq := Finset.eq_of_subset_of_card_le hh (by rw [card_range,h.1]; exact ha)
  exact hm (eq.symm ▸ hi)

/-- No row lies beyond the first block boundary at or above n. -/
theorem bounded {s : Finset ℕ} {n a : ℕ} (h : Minimal n s) (ha : n ≤ a*gap) :
    s ⊆ range (a*gap) := by
  intro i hi
  by_contra hm
  have hh : range (a*gap) ⊆ s := by
    intro j hj
    by_contra hn
    have hl := cheaper h hi hn
    have hd := (Nat.div_lt_iff_lt_mul gap_pos).mpr (mem_range.mp hj)
    exact hm (mem_range.mpr ((Nat.div_lt_iff_lt_mul gap_pos).mp
      (lt_of_le_of_lt (Nat.le_of_succ_le_succ hl) hd)))
  have eq := Finset.eq_of_subset_of_card_le hh (by rw [card_range,h.1]; exact ha)
  exact hm (eq.symm ▸ hi)

theorem last_length {a i : ℕ} (hi : i ∈ Ico (a*gap) (a*gap+gap)) :
    lengthOf i = a+1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have lo := (Nat.le_div_iff_mul_le gap_pos).mpr h₁
  have up : i / gap < a+1 := (Nat.div_lt_iff_lt_mul gap_pos).mpr (by
    rw [Nat.succ_mul]; exact h₂)
  unfold lengthOf
  rw [show i / gap = a by omega]

theorem floor_block {a b : ℕ} (hb : b ≤ gap) :
    floorCost (a*gap+b) = floorCost (a*gap) + b*(a+1) := by
  unfold floorCost
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _i ∈ range b, (a+1) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [mem_range] at hi
      exact last_length (mem_Ico.mpr ⟨by omega,by omega⟩)
    _ = _ := by simp

def choices (a b : ℕ) : Finset (Finset ℕ) :=
  ((Ico (a*gap) (a*gap+gap)).powersetCard b).image (fun t => range (a*gap) ∪ t)

theorem recover {a : ℕ} {t : Finset ℕ} (h : t ⊆ Ico (a*gap) (a*gap+gap)) :
    (range (a*gap) ∪ t) \ range (a*gap) = t := by
  ext i
  simp only [mem_sdiff, mem_range, mem_union]
  have : i ∈ t → a*gap ≤ i := fun hi => (mem_Ico.mp (h hi)).1
  grind

theorem choices_count (a b : ℕ) : (choices a b).card = gap.choose b := by
  unfold choices
  rw [card_image_of_injOn, card_powersetCard, Nat.card_Ico, Nat.add_sub_cancel_left]
  intro s hs t ht he
  rw [← recover (mem_powersetCard.mp hs).1, ← recover (mem_powersetCard.mp ht).1]
  exact congrArg (fun x => x \ range (a*gap)) he

theorem choices_all {a b : ℕ} (hb : b ≤ gap) :
    listsAll (a*gap+b) (choices a b) := by
  intro s
  rw [choices,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    have hd : Disjoint (range (a*gap)) t := by
      rw [Finset.disjoint_left]
      exact fun _ hi hj => not_lt_of_ge (mem_Ico.mp (sub hj)).1 (mem_range.mp hi)
    constructor
    · rw [card_union_of_disjoint hd,card_range,card]
    · change (∑ i ∈ range (a*gap) ∪ t, lengthOf i) = _
      rw [sum_union hd, floor_block hb]
      have he : ∑ i ∈ t, lengthOf i = b*(a+1) := by
        calc
          _ = ∑ _i ∈ t, (a+1) := sum_congr rfl (fun _ hi => last_length (sub hi))
          _ = _ := by simp [card]
      rw [he]
      rfl
  intro h
  have lo := filled (a := a) h (by omega)
  have up := bounded (a := a+1) h (by rw [Nat.succ_mul];omega)
  refine ⟨s \ range (a*gap),mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset lo⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have u := mem_range.mp (up hi)
    rw [Nat.succ_mul] at u
    exact mem_Ico.mpr ⟨le_of_not_gt (mt mem_range.mpr hn),u⟩
  · rw [card_sdiff_of_subset lo,h.1,card_range,Nat.add_sub_cancel_left]

theorem all_minima (n : ℕ) :
    ∃ c, listsAll n c ∧ c.card = gap.choose (n % gap) := by
  refine ⟨choices (n/gap) (n%gap),?_,choices_count _ _⟩
  have e : n/gap * gap + n%gap = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h := choices_all (a := n/gap) (Nat.mod_lt n gap_pos).le
  rw [e] at h
  exact h

end Many

-- Corners
namespace Many
variable [W : Width]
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
  have hp := gap_pos
  have hk2 : k+gap = i := by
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

end Many

-- Pairs
namespace Many
variable [W : Width]
open Finset
open scoped Classical

/-- The oriented pairs of corners, omitting equal and consecutive ones. -/
noncomputable def pairs (s : Finset ℕ) :=
  (s ×ˢ s).filter (fun p => Apart s p.1 p.2)

theorem mem_pairs {s : Finset ℕ} {i j : ℕ} : (i,j) ∈ pairs s ↔ Apart s i j := by
  simp only [pairs, mem_filter,mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩, h⟩⟩

theorem below_gap {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i : ℕ} (hi : i ∈ s)
    (h2 : gap ≤ i) : i - gap ∈ s := by
  exact closed_below hs hi (by simp [old, not_lt.mpr h2])

theorem pairs_count {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) :
    (pairs s).card + (n + (n-gap) + (n-gap)) = n*n := by
  have hp := gap_pos
  let t := s \ range gap
  let diag := s.image (fun i => (i,i))
  let fwd := t.image (fun i => (i,i-gap))
  let rev := t.image (fun i => (i-gap,i))
  have hd : diag.card = n := by
    unfold diag
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),hs.1]
  have ht : t.card = n-gap := by
    unfold t
    by_cases hn : gap ≤ n
    · have h : range gap ⊆ s := by simpa using filled (a := 1) hs (by simpa using hn)
      rw [card_sdiff_of_subset h,hs.1,card_range]
    · have h : s ⊆ range gap := by
        simpa using bounded (a := 1) hs (by rw [one_mul]; omega)
      rw [sdiff_eq_empty_iff_subset.mpr h,card_empty]
      omega
  have hf : fwd.card = n-gap := by
    unfold fwd
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),ht]
  have hr : rev.card = n-gap := by
    unfold rev
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.snd e),ht]
  have md (i j : ℕ) : (i,j) ∈ diag ↔ i ∈ s ∧ i = j := by simp [diag]; grind
  have mf (i j : ℕ) : (i,j) ∈ fwd ↔ i ∈ s ∧ j+gap = i := by
    simp [fwd,t]
    grind
  have mr (i j : ℕ) : (i,j) ∈ rev ↔ j ∈ s ∧ i+gap = j := by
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
    have a : i ∈ s → j+gap = i → j ∈ s := by
      rintro hi rfl
      simpa using (below_gap hs hi (by omega))
    have b : j ∈ s → i+gap = j → i ∈ s := by
      rintro hj rfl
      simpa using (below_gap hs hj (by omega))
    grind
  have hc := congrArg Finset.card eq
  rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1,
    hd,hf,hr,card_product,hs.1] at hc
  exact hc

end Many

-- Count
namespace Many
variable [W : Width]
open Finset
open scoped Classical

abbrev Arcs (q r : ℕ) (P : Rows → Rows → Prop) :=
  {p : Level q r × Level q r // P p.1.val p.2.val}

abbrev Choices (c : Finset (Finset ℕ)) := Σ s : c, ↥(pairs s.val)

omit W in
theorem twice_pairs (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith

/-- For each union, count the ordered pairs of corners it contributes. -/
theorem card_choices {n : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll n c) :
    Nat.card (Choices c) = c.card * (2 * (n.choose 2 - (n-gap))) := by
  unfold Choices
  rw [Nat.card_sigma]
  have t (s : c) : Nat.card ↥(pairs s.val) = 2 * (n.choose 2 - (n-gap)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h := pairs_count ((hc s.val).mp s.property)
    have := twice_pairs n
    omega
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

theorem card_exceptional {q r : ℕ} (h : q+1 = floorCost (r+1)) :
    Nat.card (Arcs q r exceptional) = 2 * jump (r+1) := by
  obtain ⟨c,hc,ht⟩ := all_minima (r+1)
  have eq := Nat.card_congr (Equiv.ofBijective _ (arc_bijection hc h))
  rw [← eq,card_choices hc,ht,jump]
  ring

theorem regular_count {q r : ℕ} (hq : q < floorCost (r+1)) :
    Nat.card (Arcs q r regular) = Nat.card (Arcs (q+r+gap) (r+gap) adjacent) := by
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
theorem edge_step {q r : ℕ} (h : q+1 = floorCost (r+1)) :
    edges q r = edges (q+r+gap) (r+gap) + jump (r+1) := by
  have hq : q < floorCost (r+1) := by omega
  change Nat.card (Arcs q r adjacent) / 2 =
    Nat.card (Arcs (q+r+gap) (r+gap) adjacent) / 2 + jump (r+1)
  rw [split_count hq,regular_count hq,card_exceptional h]
  omega

theorem stable_step {q r : ℕ} (hi : q+1 < floorCost (r+1)) :
    Isomorphic q r (q+r+gap) (r+gap) := by
  have hq : q < floorCost (r+1) := by omega
  refine ⟨growEquiv hq,?_⟩
  intro x y
  have hx := room_level hq x
  have hy := room_level hq y
  have he := x.property.2.trans y.property.2.symm
  have ha : Interior x.val := by
    unfold Interior; rwa [x.property.1,x.property.2]
  have hb : Interior (grow x.val) := by
    unfold Interior
    rw [size_grow,score_grow hx,x.property.1,x.property.2]
    exact shift_interior hq
  rw [growEquiv_val,growEquiv_val,interior_regular ha he,
    interior_regular hb (by rw [score_grow hx,score_grow hy,he]),regular_grow hx hy he]

theorem law : GrowthLaw := by
  refine ⟨exists_window, ?_⟩
  intro q r hl hu
  refine ⟨at_top hl hu,at_top ?_ ?_,stable_step,edge_step⟩
  · rw [floor_step]
    omega
  · have := shift_interior hu
    omega

end Many

theorem many_result : AnyNumberOfDiagrams := fun d hd => @Many.law ⟨d,hd⟩
#print axioms many_result
