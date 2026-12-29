import Words

/-! Bit sets describing the start, nonempty endpoints and tied ends.
The proofs are uniform in the number of labels. -/
namespace Rings.Packed
open Rooms
variable {m y : Nat}

def someMask (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => someMask p k ||| p k

def everyMask (w : Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => 2^(2^w)-1
  | k+1 => everyMask w p k &&& p k

theorem some_iff (p : Nat → Nat) (k y : Nat) :
    bit (someMask p k) y ↔ ∃ j, j<k ∧ bit (p j) y := by
  induction k with
  | zero => simp [someMask]
  | succ k ih =>
    rw [someMask,bor,ih]
    constructor
    · rintro (⟨j,l,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,l,h⟩
      by_cases e : j=k
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨j,by omega,h⟩

theorem every_iff {w : Nat} (p : Nat → Nat) (k : Nat) (hy : y < 2^w) :
    bit (everyMask w p k) y ↔ ∀ j, j<k → bit (p j) y := by
  induction k with
  | zero => simp [everyMask,hy]
  | succ k ih =>
    rw [everyMask,band,ih]
    constructor
    · intro h j l
      by_cases e : j=k
      · subst j; exact h.2
      · exact h.1 j (by omega)
    · exact fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩

def A (m j : Nat) := high (m+m) j
def B (m j : Nat) := high (m+m) (m+j)
def nonzero (m : Nat) := someMask (A m) m &&& someMask (B m) m
def whole (m : Nat) := everyMask (m+m) (fun j => A m j &&& B m j) m
def parts (m : Nat) := nonzero m &&& everyMask (m+m) (fun j => A m j ^^^ B m j) m
def equal (m : Nat) :=
  minus (2^(2^(m+m))-1) (someMask (fun j => A m j ^^^ B m j) m)

theorem first (hy : Size m y) (j : Fin m) : bit (A m j) y ↔ (view m y).1 j := by
  rw [A,high_iff (by omega)]
  exact and_iff_right hy

theorem second (hy : Size m y) (j : Fin m) : bit (B m j) y ↔ (view m y).2 j := by
  rw [B,high_iff (by omega)]
  exact and_iff_right hy

theorem valid_mask (m : Nat) : Shows m (nonzero m) Valid := by
  intro y hy
  rw [nonzero,band,some_iff,some_iff,Valid,present,present]
  exact and_congr
    ⟨fun ⟨i,h,u⟩ => ⟨⟨i,h⟩,(first hy ⟨i,h⟩).mp u⟩,
      fun ⟨i,h⟩ => ⟨i,i.isLt,(first hy i).mpr h⟩⟩
    ⟨fun ⟨i,h,u⟩ => ⟨⟨i,h⟩,(second hy ⟨i,h⟩).mp u⟩,
      fun ⟨i,h⟩ => ⟨i,i.isLt,(second hy i).mpr h⟩⟩

theorem whole_mask (m : Nat) : Shows m (whole m) (fun p => p = filled) := by
  intro y hy
  rw [whole,every_iff _ _ hy]
  constructor
  · intro h
    refine Prod.ext (under_eq (below_all _) ?_) (under_eq (below_all _) ?_)
    · exact fun i _ => (first hy i).mp ((band ..).mp (h i i.isLt)).1
    · exact fun i _ => (second hy i).mp ((band ..).mp (h i i.isLt)).2
  · intro h j hj
    rw [band,first hy ⟨j,hj⟩,second hy ⟨j,hj⟩,h]
    exact ⟨trivial,trivial⟩

theorem different (hy : Size m y) (j : Fin m) :
    bit (A m j ^^^ B m j) y ↔ ¬ ((view m y).1 j ↔ (view m y).2 j) := by
  rw [←first hy j,←second hy j]
  simp only [bit,Nat.testBit_xor]
  cases (A m j).testBit y <;> cases (B m j).testBit y <;> decide

theorem parts_mask (m : Nat) : Shows m (parts m) Split := by
  intro y hy
  rw [parts,band,valid_mask m y hy,every_iff _ _ hy,Split]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have u (j : Fin m) := (different hy j).mp (h j j.isLt)
    refine ⟨?_,?_⟩
    · intro i
      have := u i
      grind
    · intro i hi hj
      exact u i (iff_of_true hi hj)
  · rintro ⟨a,b⟩ j hj
    apply (different hy ⟨j,hj⟩).mpr
    intro iff
    rcases a ⟨j,hj⟩ with u|v
    · exact b _ u (iff.mp u)
    · exact b _ (iff.mpr v) v

theorem equal_mask (m : Nat) : Shows m (equal m) (fun p => p.1=p.2) := by
  intro y hy
  rw [equal,rem,bit_string,and_iff_right (show y < 2^(m+m) from hy),some_iff]
  constructor
  · intro h
    funext i
    apply propext
    apply Classical.byContradiction
    intro ne
    exact h ⟨i,i.isLt,(different hy i).mpr ne⟩
  · rintro e ⟨j,hj,u⟩
    exact (different hy ⟨j,hj⟩).mp u (by rw [e])

end Rings.Packed
