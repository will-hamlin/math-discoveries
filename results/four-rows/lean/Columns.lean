import Board

/-! A word of four-bit columns and its representation on the board in Game.
We keep the same artificial gap between consecutive columns. -/
namespace Strip.Scan
set_option linter.unusedSimpArgs false

def pack : List Nat → Nat
  | [] => 0
  | x::xs => x ||| (pack xs <<< 5)

def Fits (xs : List Nat) := ∀ x ∈ xs, x < 16

@[simp] theorem fits_cons {x : Nat} {xs : List Nat} :
    Fits (x::xs) ↔ x < 16 ∧ Fits xs := by simp [Fits]

theorem bit_small {x i : Nat} (h : x < 16) (b : has x i) : i < 4 := by
  apply Classical.byContradiction
  intro h'
  have e := Nat.le_of_not_gt h'
  have a : x < 2^i := Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i from e))
  simp [has,Nat.testBit_lt_two_pow a] at b

theorem fifteen (j : Nat) : has 15 j ↔ j < 4 := by
  refine ⟨bit_small (by decide),fun h => ?_⟩
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> unfold has <;> decide

theorem lead {x i : Nat} (xs : List Nat) (hi : i < 5) :
    has (pack (x::xs)) i ↔ has x i := by
  simp [pack,has,Nat.testBit_shiftLeft,Nat.not_le.mpr hi]

theorem tail_bit {x : Nat} (hx : x < 16) (xs : List Nat) (j : Nat) :
    has (pack (x::xs)) (5+j) ↔ has (pack xs) j := by
  have h : ¬has x (5+j) := fun q => by have := bit_small hx q; omega
  rw [pack,hor,or_iff_right h]
  simp [has,Nat.testBit_shiftLeft]

theorem head_bit {xs : List Nat} {i : Nat} (hi : i < 5) :
    has (pack xs) i ↔ has (xs.headD 0) i := by
  cases xs with
  | nil => rfl
  | cons x xs => exact lead xs hi

theorem pack_head {xs : List Nat} (h : Fits xs) : xs.headD 0 < 16 := by
  cases xs with
  | nil => decide
  | cons _ _ => exact (fits_cons.mp h).1

theorem packed {xs : List Nat} (h : Fits xs) : sub (pack xs) (strip xs.length) := by
  induction xs with
  | nil => exact sub_self _
  | cons x xs ih =>
    obtain ⟨u,v⟩ := fits_cons.mp h
    apply subset.mpr
    intro i a
    rw [List.length_cons,strip,hor]
    rw [pack,hor] at a
    rcases a with b|b
    · exact Or.inl ((fifteen _).mpr (bit_small u b))
    · simp only [has,Nat.testBit_shiftLeft,Bool.and_eq_true] at b ⊢
      exact Or.inr ⟨b.1,subset.mp (ih v) _ b.2⟩

theorem same_pack {xs ys : List Nat} (x : Fits xs) (y : Fits ys)
    (n : xs.length = ys.length) (e : pack xs = pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using n.symm
  | cons a as ih =>
    cases ys with
    | nil => simp at n
    | cons b bs =>
      obtain ⟨ha,hs⟩ := fits_cons.mp x
      obtain ⟨hb,ht⟩ := fits_cons.mp y
      have h : a = b := by
        apply Strip.ext
        intro i
        by_cases hi : i < 5
        · rw [← lead as hi,e,lead bs hi]
        · exact iff_of_false (fun g => by have := bit_small ha g; omega)
            (fun g => by have := bit_small hb g; omega)
      have t : pack as = pack bs := by
        apply Strip.ext
        intro i
        rw [← tail_bit ha as i,e,tail_bit hb bs i]
      have h' := ih hs ht (by simpa using n) t
      rw [h,h']

theorem unpack {n s : Nat} (h : sub s (strip n)) :
    ∃ xs, Fits xs ∧ xs.length = n ∧ pack xs = s := by
  induction n generalizing s with
  | zero => exact ⟨[],by simp [Fits],rfl,(sub_zero h).symm⟩
  | succ n ih =>
    let x := s &&& 15
    have hx : x < 16 := Nat.lt_succ_of_le Nat.and_le_right
    have g : sub (s >>> 5) (strip n) := by
      apply subset.mpr
      intro i a
      have b := subset.mp h (5+i) (by simpa [has,Nat.testBit_shiftRight] using a)
      rw [strip,hor,fifteen] at b
      simpa [has,Nat.testBit_shiftLeft] using b.resolve_left (by omega)
    obtain ⟨xs,hs,hn,he⟩ := ih g
    refine ⟨x::xs,fits_cons.mpr ⟨hx,hs⟩,by simp [hn],?_⟩
    apply Strip.ext
    intro i
    by_cases hi : i < 5
    · have m := subset.mp h i
      simp only [strip,hor,fifteen] at m
      have u : ¬has (strip n <<< 5) i := by simp [has,Nat.testBit_shiftLeft,Nat.not_le.mpr hi]
      rw [lead xs hi,show x = s &&& 15 by rfl,hand,fifteen]
      exact ⟨And.left,fun a => ⟨a,(m a).resolve_right u⟩⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [tail_bit hx,he]
      simp only [has,Nat.testBit_shiftRight]

end Strip.Scan
