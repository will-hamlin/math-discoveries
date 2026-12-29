import Std

/-! LinkStones on a sequence of copies of a fixed graph. Integer masks
name sets of vertices in a column. Table entries are neighbor masks. -/
namespace Chain

def has (s i : Nat) : Prop := s.testBit i = true
def sub (a b : Nat) : Prop := a &&& b = a
def diff (a b : Nat) : Nat := a ^^^ (a &&& b)
infixl:68 " ∖ₘ " => Chain.diff

instance (a b : Nat) : Decidable (sub a b) := inferInstanceAs (Decidable (a &&& b = a))


theorem ext {s t : Nat} (h : ∀ i, has s i ↔ has t i) : s = t :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr (h i)

theorem iseq {s t : Nat} : s = t ↔ ∀ i, has s i ↔ has t i :=
  ⟨by rintro rfl i; rfl,ext⟩
@[simp] theorem hand (s t i : Nat) : has (s &&& t) i ↔ has s i ∧ has t i := by
  simp [has]
@[simp] theorem hor (s t i : Nat) : has (s ||| t) i ↔ has s i ∨ has t i := by
  simp [has]
@[simp] theorem hzero (i : Nat) : ¬has 0 i := by simp [has]
@[simp] theorem hdiff (s t i : Nat) : has (s ∖ₘ t) i ↔ has s i ∧ ¬has t i := by
  simp only [has,diff,Nat.testBit_and,Nat.testBit_xor]
  cases s.testBit i <;> cases t.testBit i <;> decide

theorem subset {s t : Nat} : sub s t ↔ ∀ i, has s i → has t i := by
  rw [sub,iseq]
  simp only [hand]
  exact ⟨fun h i hi => ((h i).mpr hi).2,fun h i => ⟨And.left,fun x => ⟨x,h i x⟩⟩⟩

theorem witness {s : Nat} (h : s ≠ 0) : ∃ i, has s i := by
  apply Classical.byContradiction
  intro g
  exact h (ext fun i => ⟨fun h => (g ⟨i,h⟩).elim,fun h => (hzero i h).elim⟩)

theorem ne_of_has {s i : Nat} (h : has s i) : s ≠ 0 := by
  rintro rfl
  exact hzero i h

theorem sub.le {s t : Nat} (h : sub s t) : s ≤ t := (show s &&& t = s from h) ▸ Nat.and_le_right

theorem sub.trans {s t u : Nat} (a : sub s t) (b : sub t u) : sub s u :=
  subset.mpr fun i hi => subset.mp b i (subset.mp a i hi)

theorem sub_self (x : Nat) : sub x x := by simp [sub]
theorem sub_zero {s : Nat} (h : sub s 0) : s = 0 := by simpa [sub,eq_comm] using h
theorem diff_sub (x y : Nat) : sub (x ∖ₘ y) x :=
  subset.mpr (fun _ h => ((hdiff ..).mp h).1)

abbrev Graph := List Nat
def size (g : Graph) := 2^g.length
@[simp] theorem size_pos (g : Graph) : 0 < size g := Nat.two_pow_pos _
@[simp] theorem size_ne (g : Graph) : size g ≠ 0 := Nat.ne_of_gt (size_pos _)

/-- Union of the neighborhoods of all set bits in x. -/
def near : Graph → Nat → Nat
  | [], _ => 0
  | a::g, x => (if x%2 = 1 then a else 0) ||| near g (x/2)

@[simp] theorem near_zero (g : Graph) : near g 0 = 0 := by
  induction g <;> simp_all [near]

def edge (g : Graph) (j i : Nat) : Prop := has (g[j]?.getD 0) i

theorem near_iff (g : Graph) (x i : Nat) :
    has (near g x) i ↔ ∃ j, has x j ∧ edge g j i := by
  induction g generalizing x with
  | nil => simp [near,edge]
  | cons a g ih =>
    have hl : has x 0 ↔ x%2 = 1 := by simp [has,Nat.testBit_zero]
    have hs (j : Nat) : has (x/2) j ↔ has x (j+1) := by
      simp [has,show x / 2 = x >>> 1 from rfl,Nat.testBit_shiftRight,Nat.add_comm]
    have u : has (if x%2 = 1 then a else 0) i ↔ has x 0 ∧ has a i := by
      rw [hl]
      split <;> simp_all
    rw [near,hor,u,ih]
    constructor
    · rintro (⟨h,h'⟩ | ⟨j,h,h'⟩)
      · exact ⟨0,h,h'⟩
      · exact ⟨j+1,(hs j).mp h,h'⟩
    · rintro ⟨j,h,h'⟩
      cases j with
      | zero => exact Or.inl ⟨h,h'⟩
      | succ j => exact Or.inr ⟨j,(hs j).mpr h,h'⟩

def cover (g : Graph) (p x : Nat) := x ||| near g x ||| p
def need (g : Graph) (p x y : Nat) := y ∖ₘ cover g p x

theorem need_iff {g : Graph} {p x y z : Nat} :
    sub (need g p x y) z ↔ sub y (cover g p x ||| z) := by
  simp only [subset,need,hdiff,hor]
  grind

theorem same_ok (g : Graph) (p x z : Nat) : sub (need g p x x) z := by
  apply need_iff.mpr
  exact subset.mpr fun i h => (hor ..).mpr (Or.inl
    ((hor ..).mpr (Or.inl ((hor ..).mpr (Or.inl h)))))

/-- A legal update including the option to leave everything alone. -/
def Grow (g : Graph) : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | p, x::xs, y::ys =>
    y < size g ∧ sub x y ∧ sub (need g p x y) (xs.headD 0) ∧ Grow g x xs ys
  | _, _, _ => False

/-- Inspect individual cells. A new bit must have an old neighbor one
column to either side or in its column according to the given graph. -/
def OldNeighbors (g : Graph) : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | p, x::xs, y::ys =>
    y < size g ∧ (∀ i, has x i → has y i) ∧
      (∀ i, has y i → ¬has x i →
        has p i ∨ has (xs.headD 0) i ∨ ∃ j, has x j ∧ edge g j i) ∧
      OldNeighbors g x xs ys
  | _, _, _ => False

theorem vertex_rule {g : Graph} {p : Nat} {xs ys : List Nat} :
    Grow g p xs ys ↔ OldNeighbors g p xs ys := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp [Grow,OldNeighbors]
  | cons x xs ih =>
    cases ys with
    | nil => exact Iff.rfl
    | cons y ys =>
      rw [Grow,OldNeighbors,need_iff]
      simp only [subset,cover,hor,near_iff,ih]
      grind

def vacancies (g : Graph) : List Nat → Nat
  | [] => 0
  | x::xs => size g - x + vacancies g xs

theorem smaller {g : Graph} {p : Nat} {xs ys : List Nat} (h : Grow g p xs ys) :
    vacancies g ys ≤ vacancies g xs ∧
      (xs ≠ ys → vacancies g ys < vacancies g xs) := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all [Grow]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,subxy,_,tail⟩ := h
      obtain ⟨hle,hlt⟩ := ih tail
      have hx := subxy.le
      rw [vacancies,vacancies]
      refine ⟨by omega,?_⟩
      intro hn
      by_cases he : x = y
      · have := hlt (fun e => hn (by rw [he,e]))
        omega
      · omega

/-- A turn must change at least one cell. -/
def Move (g : Graph) (xs ys : List Nat) : Prop := Grow g 0 xs ys ∧ xs ≠ ys

def Losing (g : Graph) (xs : List Nat) : Prop :=
  ∀ ys, Move g xs ys → ¬ Losing g ys
termination_by vacancies g xs
decreasing_by
  have h : Move g xs ys := by assumption
  exact (smaller h.1).2 h.2

end Chain
