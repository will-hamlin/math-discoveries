import Columns

/-! A later turn can fill any nonempty subset of cells which already
touch an occupied cell. In a left-to-right scan we delay the test against
the next column until we arrive there. -/
namespace Strip.Scan
set_option linter.unusedSimpArgs false

def cover (p x : Nat) := x ||| (x <<< 1) ||| (x >>> 1) ||| p
def need (p x y : Nat) := y ∖ₘ cover p x

/-- Allow an unchanged board here. Strict growth is checked separately. -/
def Grow : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | p, x::xs, y::ys =>
    y < 16 ∧ sub x y ∧ sub (need p x y) (xs.headD 0) ∧ Grow x xs ys
  | _, _, _ => False

theorem Grow.fits {p : Nat} {xs ys : List Nat} (h : Grow p xs ys) : Fits ys := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp [Grow,Fits] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact fits_cons.mpr ⟨h.1,ih h.2.2.2⟩

theorem Grow.length {p : Nat} {xs ys : List Nat} (h : Grow p xs ys) :
    xs.length = ys.length := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp [Grow] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih h.2.2.2)

theorem need_iff {p x y z : Nat} : sub (need p x y) z ↔ sub y (cover p x ||| z) := by
  simp only [subset,need,hdiff,hor]
  grind

def room (p a : Nat) := a ||| near a ||| p

theorem room_head {p x i : Nat} {xs : List Nat} (hx : x < 16) (hi : i < 4) :
    has (room p (pack (x::xs))) i ↔ has (cover p x ||| xs.headD 0) i := by
  simp only [room,near,cover,hor]
  have u (a j k : Nat) : has (a >>> j) k ↔ has a (j+k) := by
    simp only [has,Nat.testBit_shiftRight]
  have v (a j k : Nat) : has (a <<< j) k ↔ j ≤ k ∧ has a (k-j) := by
    simp only [has,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [u,u,v,v,u,v,lead xs (by omega),lead xs (by omega),lead xs (by omega),
      tail_bit hx xs i,head_bit (by omega : i < 5)]
  grind

theorem room_tail {p x : Nat} {xs : List Nat} (hp : p < 16) (hx : x < 16) (j : Nat) :
    has (room p (pack (x::xs))) (5+j) ↔ has (room x (pack xs)) j := by
  have off : ¬has p (5+j) := fun b => by have := bit_small hp b; omega
  have low : ¬has (pack (x::xs)) 4 := by
    rw [lead xs (by decide)]
    exact fun b => by have := bit_small hx b; omega
  have shr (a i k : Nat) : has (a >>> i) k ↔ has a (i+k) := by
    simp only [has,Nat.testBit_shiftRight]
  have shl (a i k : Nat) : has (a <<< i) k ↔ i ≤ k ∧ has a (k-i) := by
    simp only [has,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have a : has (pack (x::xs) <<< 1) (5+j) ↔ has (pack xs <<< 1) j := by
    rw [shl,shl]
    cases j with
    | zero => simp [low]
    | succ j => rw [show 5+(j+1)-1 = 5+j by omega,tail_bit hx]; simp; omega
  have b : has (pack (x::xs) <<< 5) (5+j) ↔ has x j ∨ has (pack xs <<< 5) j := by
    rw [shl,pack,hor]
    simp
  simp only [room,near,hor,a,b,shr,show 1+(5+j) = 5+(1+j) by omega,
    tail_bit hx,off]
  grind

theorem grow_cons {p x y : Nat} {xs ys : List Nat}
    (hp : p < 16) (hx : x < 16) (hy : y < 16) :
    (sub (pack (x::xs)) (pack (y::ys)) ∧
      sub (pack (y::ys)) (room p (pack (x::xs)))) ↔
    sub x y ∧ sub (need p x y) (xs.headD 0) ∧
      sub (pack xs) (pack ys) ∧ sub (pack ys) (room x (pack xs)) := by
  rw [need_iff]
  simp only [subset]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have g : i < 5 := by have := bit_small hx hi; omega
      exact (lead ys g).mp (a i ((lead xs g).mpr hi))
    · intro i hi
      have g := bit_small hy hi
      exact (room_head hx g).mp (b i ((lead ys (by omega)).mpr hi))
    · intro j hj
      exact (tail_bit hy ys j).mp (a _ ((tail_bit hx xs j).mpr hj))
    · intro j hj
      exact (room_tail hp hx j).mp (b _ ((tail_bit hy ys j).mpr hj))
  · rintro ⟨a,b,c,d⟩
    constructor
    · intro i hi
      by_cases h : i < 5
      · exact (lead ys h).mpr (a _ ((lead xs h).mp hi))
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
        exact (tail_bit hy ys j).mpr (c _ ((tail_bit hx xs j).mp hi))
    · intro i hi
      by_cases h : i < 5
      · have a' := (lead ys h).mp hi
        exact (room_head hx (bit_small hy a')).mpr (b i a')
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
        exact (room_tail hp hx j).mpr (d _ ((tail_bit hy ys j).mp hi))

theorem grow_iff {p : Nat} {xs ys : List Nat} (hp : p < 16)
    (hx : Fits xs) (hy : Fits ys) (hn : xs.length = ys.length) :
    Grow p xs ys ↔ sub (pack xs) (pack ys) ∧ sub (pack ys) (room p (pack xs)) := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => simp [Grow,pack,sub]
    | cons _ _ => simp at hn
  | cons x xs ih =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      obtain ⟨a,b⟩ := fits_cons.mp hx
      obtain ⟨c,d⟩ := fits_cons.mp hy
      rw [Grow,grow_cons hp a c,ih a b d (by simpa using hn),and_iff_right c]

end Strip.Scan
