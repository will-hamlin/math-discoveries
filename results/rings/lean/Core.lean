import Masks

/-! A concrete update acting on two arbitrary-precision bit sets.
Only the two layers are needed. Tying the ends changes the maximality
test, so openings are read before the final unrestricted maximization. -/
namespace Rings.Packed
open Rooms

variable {m x y : Nat}
abbrev Reg := Nat × Nat
def startReg (m : Nat) : Reg := (parts m,whole m)

def free (m : Nat) (s : Reg) : Nat :=
  minus (nonzero m) (closure m true false s.2 ||| closure m false true s.2 |||
    closure m true true s.1)

def update (m : Nat) (s : Reg) : Reg := (s.2,maxes m (free m s))

def code (m i : Nat) := 2^i ||| 2^(m+i)
def openingBit (m f : Nat) :=
  let v := maxes m (f &&& equal m)
  (List.range m).any fun i => v.testBit (code m i)

def Signal (m : Nat) (r : Reg) (z : Frame m) := Shows m r.1 z.1 ∧ Shows m r.2 z.2
theorem init_signal (m : Nat) : Signal m (startReg m) (seed m) :=
  ⟨parts_mask _,whole_mask _⟩

theorem free_signal {s : Reg} {z : Frame m} (g : Signal m s z) :
    Shows m (free m s) (Free z) := by
  intro y hy
  rw [free,rem,valid_mask m _ hy,bor,bor,closure_iff g.2 _ _ hy,
    closure_iff g.2 _ _ hy, closure_iff g.1 _ _ hy]
  simp only [goes,if_true,Bool.false_eq_true,if_false,Free,Open,Cross,Le]
  grind

theorem update_signal {s : Reg} {z : Frame m} (g : Signal m s z) :
    Signal m (update m s) (step z) := ⟨g.2,maxes_show (free_signal g)⟩

theorem code_size (i : Fin m) : Size m (code m i) :=
  Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by omega))
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem code_view (i : Fin m) : view m (code m i) = seedPair i := by
  apply Prod.ext
  · funext j
    apply propext
    change bit (code m i) j.val ↔ j=i
    rw [code,bor,bit_unit,bit_unit]
    omega
  · funext j
    apply propext
    change bit (code m i) (m+j.val) ↔ j=i
    rw [code,bor,bit_unit,bit_unit]
    omega

theorem ties {d f : Nat} (h : Shows m f (eligible d)) :
    Shows m (f &&& equal m) (Candidate d True) := by
  intro y hy
  rw [band,h y hy,equal_mask m y hy,Candidate]
  simp

theorem initial_iff {d f : Nat} (h : Shows m f (eligible d)) :
    openingBit m f = true ↔ First (ring (d+1)) m := by
  rw [first_iff (by omega),Nat.add_sub_cancel,openingBit,List.any_eq_true]
  have g := maxes_show (ties h)
  constructor
  · rintro ⟨i,hk,hb⟩
    let j : Fin m := ⟨i,List.mem_range.mp hk⟩
    refine ⟨j,?_⟩
    rw [←code_view j]
    exact (g _ (code_size j)).mp hb
  · rintro ⟨i,hi⟩
    refine ⟨i,List.mem_range.mpr i.isLt,?_⟩
    rw [←code_view i] at hi
    exact (g _ (code_size i)).mpr hi

/-- A stream of output bits for lengths 2,3,... . -/
def flash (m : Nat) (s : Reg) := openingBit m (free m s)
def atTime (m : Nat) : Nat → Reg
  | 0 => startReg m
  | k+1 => update m (atTime m k)

theorem tracking (m k : Nat) : Signal m (atTime m k) (orbit m k) := by
  induction k with
  | zero => exact init_signal m
  | succ k ih => exact update_signal ih

theorem atOne (m : Nat) : openingBit m (nonzero m) = true ↔ First (ring 1) m :=
  initial_iff (d := 0) (valid_mask m)

theorem output (m k : Nat) : flash m (atTime m k) = true ↔ First (ring (k+2)) m :=
  initial_iff (d := k+1) (free_signal (tracking m k))

end Rings.Packed
