import Std

/-! LinkStones on a four-row strip. Index row r, column c (both zero-based)
by 5*c+r. The fifth bit in every column is a gap. Restricting distance-one
and distance-five neighbors to the board gives ordinary side adjacency. -/
namespace Strip

def has (s i : Nat) : Prop := s.testBit i = true
def sub (a b : Nat) : Prop := a &&& b = a
def apart (a b : Nat) : Prop := a &&& b = 0
def diff (a b : Nat) : Nat := a ^^^ (a &&& b)
infixl:68 " ∖ₘ " => Strip.diff

instance (a b : Nat) : Decidable (sub a b) := inferInstanceAs (Decidable (a &&& b = a))
instance (a b : Nat) : Decidable (apart a b) := inferInstanceAs (Decidable (a &&& b = 0))

def near (s : Nat) : Nat := (s <<< 1) ||| (s >>> 1) ||| (s <<< 5) ||| (s >>> 5)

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

theorem disjoint {s t : Nat} : apart s t ↔ ∀ i, has s i → ¬has t i := by
  rw [apart,iseq]
  simp only [hand,hzero,iff_false,not_and]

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

theorem apart.symm {s t : Nat} (h : apart s t) : apart t s :=
  disjoint.mpr fun i hi h' => disjoint.mp h i h' hi

theorem near_iff (s i : Nat) :
    has (near s) i ↔ ∃ j, has s j ∧ (j+1=i ∨ i+1=j ∨ j+5=i ∨ i+5=j) := by
  simp only [near,hor]
  simp only [has,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (((⟨h,a⟩|a)|⟨h,a⟩)|a) <;> exact ⟨_,a,by omega⟩
  · rintro ⟨j,h,a|a|a|a⟩
    · exact .inl (.inl (.inl ⟨by omega,by rwa [show i-1=j by omega]⟩))
    · exact .inl (.inl (.inr (by rwa [show 1+i=j by omega])))
    · exact .inl (.inr ⟨by omega,by rwa [show i-5=j by omega]⟩)
    · exact .inr (by rwa [show 5+i=j by omega])

theorem mono {s t : Nat} (h : sub s t) : sub (near s) (near t) := by
  apply subset.mpr
  intro i hi
  obtain ⟨j,hj,d⟩ := (near_iff _ _).mp hi
  exact (near_iff _ _).mpr ⟨j,subset.mp h j hj,d⟩

theorem noEdge {s t : Nat} (h : apart (near s) t) : apart (near t) s := by
  apply disjoint.mpr
  intro i hi hs
  obtain ⟨j,hj,d⟩ := (near_iff _ _).mp hi
  exact disjoint.mp h j ((near_iff _ _).mpr ⟨i,hs,by omega⟩) hj

theorem near_or (s t : Nat) : near (s ||| t) = near s ||| near t := by
  apply ext
  intro i
  simp only [hor,near_iff]
  constructor
  · rintro ⟨j,h|h,d⟩
    · exact .inl ⟨j,h,d⟩
    · exact .inr ⟨j,h,d⟩
  · rintro (⟨j,h,d⟩|⟨j,h,d⟩)
    · exact ⟨j,.inl h,d⟩
    · exact ⟨j,.inr h,d⟩

@[simp] theorem near_zero : near 0 = 0 := by decide

/-- The vacant cells are partitioned into hidden cells and playable marks. -/
structure Pos where
  w : Nat
  b : Nat
  deriving DecidableEq, Repr

def Pos.size (s : Pos) := s.w ||| s.b
def Pos.Valid (s : Pos) : Prop := apart s.w s.b
def legal (s : Pos) (m : Nat) : Prop := m ≠ 0 ∧ sub m s.b
def expose (s : Pos) (m : Nat) : Nat := s.w &&& near m
def advance (s : Pos) (m x : Nat) : Pos := ⟨s.w ∖ₘ x, (s.b ∖ₘ m) ||| x⟩
def play (s : Pos) (m : Nat) : Pos := advance s m (expose s m)

theorem play_valid {s : Pos} (h : s.Valid) (m : Nat) : (play s m).Valid := by
  apply disjoint.mpr
  intro i
  have := disjoint.mp h i
  simp only [play,advance,expose,hand,hor,hdiff]
  grind

theorem play_size {s : Pos} (hs : s.Valid) {m : Nat} (hm : sub m s.b) :
    (play s m).size = s.size ∖ₘ m := by
  apply ext
  intro i
  have := disjoint.mp hs i
  have ha := subset.mp hm i
  simp only [play,advance,expose,Pos.size,hand,hor,hdiff]
  grind

theorem smaller {s : Pos} (hs : s.Valid) {m : Nat} (hm : legal s m) :
    (play s m).size < s.size := by
  have subm := subset.mp hm.2
  have h : sub (play s m).size s.size := by
    apply subset.mpr
    intro i
    simp only [Pos.size,play,advance,expose,hand,hor,hdiff]
    grind
  apply Nat.lt_of_le_of_ne h.le
  intro e
  obtain ⟨i,hi⟩ := witness hm.1
  have hd := disjoint.mp hs i
  have he := iseq.mp e i
  specialize subm i
  simp only [Pos.size,play,advance,expose,hand,hor,hdiff] at he
  grind

/-- A turn takes any nonempty subset of the old marks. The opponent
inherits the remaining marks and the hidden cells exposed by that move. -/
def Wins (s : Pos) : Prop := ∃ _ : s.Valid, ∃ m, ∃ _ : legal s m, ¬Wins (play s m)
termination_by s.size
decreasing_by exact smaller (by assumption) (by assumption)

theorem wins {s : Pos} (h : s.Valid) :
    Wins s ↔ ∃ m, legal s m ∧ ¬Wins (play s m) := by
  rw [Wins]
  exact ⟨fun ⟨_,m,hg,a⟩ => ⟨m,hg,a⟩,fun ⟨m,hg,a⟩ => ⟨h,m,hg,a⟩⟩

/-- Four cells per column. No wraparound. -/
def strip : Nat → Nat
  | 0 => 0
  | n+1 => 15 ||| (strip n <<< 5)

def site (x r : Nat) := 2^(5*x+r)
def opening (n x r : Nat) : Pos :=
  let a := site x r
  ⟨strip n ∖ₘ (a ||| near a),strip n &&& near a⟩

def FirstWins (n : Nat) : Prop := ∃ x < n, ∃ r < 4, ¬Wins (opening n x r)
def Goal : Prop := ∀ n : Nat, 0 < n → (FirstWins n ↔ 3 ≤ n)

end Strip
