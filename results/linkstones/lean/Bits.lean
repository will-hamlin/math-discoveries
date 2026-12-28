import Symmetry

/- Three fixed bit permutations implement the grid reflections. The small
   index checks below prove exactly which source square each bit uses. -/
namespace LinkStones
namespace Bits

def exchange (n : Nat) (m s : Board) :=
  ((s >>> n) &&& m) |||
    (~~~m &&& (((s &&& m) <<< n) ||| (s &&& ~~~(m <<< n))))

def source (n : Nat) (m : Board) (i : Nat) : Nat :=
  if m.getLsbD i then n+i
  else if decide (i < 64) && !decide (i < n) && m.getLsbD (i-n) then i-n else i

theorem from_source (n : Nat) (m s : Board) (i : Nat) :
    (exchange n m s).getLsbD i = s.getLsbD (source n m i) := by
  by_cases hi : i < 64
  · simp only [exchange,source,BitVec.getLsbD_or,BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_not,
      hi,decide_true,Bool.true_and]
    cases m.getLsbD i <;> cases m.getLsbD (i-n) <;> cases decide (i < n) <;> simp
  · have h : 64 ≤ i := by omega
    simp only [source,BitVec.getLsbD_of_ge _ _ h,hi,decide_false,Bool.false_and,
      Bool.false_eq_true,if_false]

def verticalBits (s : Board) :=
  exchange 4 0x0f0f0f0f0f0f0f0f (exchange 2 0x3333333333333333 (exchange 1 0x5555555555555555 s))

theorem vertical_eq (s : Board) : verticalBits s = change vertical s := by
  have h : ∀ i : Square,
      source 1 0x5555555555555555 (source 2 0x3333333333333333 (source 4 0x0f0f0f0f0f0f0f0f (i.val))) = (vertical.f i).val := by
    decide +kernel
  apply extBoard
  intro i
  rw [has_change]
  simp only [has,verticalBits,from_source,h i]

def horizontalBits (s : Board) :=
  exchange 32 0x00000000ffffffff (exchange 16 0x0000ffff0000ffff (exchange 8 0x00ff00ff00ff00ff s))

theorem horizontal_eq (s : Board) : horizontalBits s = change horizontal s := by
  have h : ∀ i : Square,
      source 8 0x00ff00ff00ff00ff (source 16 0x0000ffff0000ffff (source 32 0x00000000ffffffff (i.val))) = (horizontal.f i).val := by
    decide +kernel
  apply extBoard
  intro i
  rw [has_change]
  simp only [has,horizontalBits,from_source,h i]

def diagonalBits (s : Board) :=
  exchange 28 0x00000000f0f0f0f0 (exchange 14 0x0000cccc0000cccc (exchange 7 0x00aa00aa00aa00aa s))

theorem diagonal_eq (s : Board) : diagonalBits s = change diagonal s := by
  have h : ∀ i : Square,
      source 7 0x00aa00aa00aa00aa (source 14 0x0000cccc0000cccc (source 28 0x00000000f0f0f0f0 (i.val))) = (diagonal.f i).val := by
    decide +kernel
  apply extBoard
  intro i
  rw [has_change]
  simp only [has,diagonalBits,from_source,h i]

def onPair (f : Board → Board) (p : Pattern) : Pattern := (f p.1,f p.2)
def orient (code : Nat) (p : Pattern) : Pattern :=
  let a := if code.testBit 0 then onPair verticalBits p else p
  let b := if code.testBit 1 then onPair horizontalBits a else a
  if code.testBit 2 then onPair diagonalBits b else b

theorem oriented (p : Pattern) (code : Nat) (h : Ready p) : Ready (orient code p) := by
  have aux (s : Pattern) (g : Reflection) (f : Board → Board)
      (e : ∀ x, f x = change g x) (b : Bool) (k : Ready s) :
      Ready (if b then onPair f s else s) := by
    rw [funext e]
    split
    · exact k.reflect g
    · exact k
  unfold orient
  exact aux _ _ _ diagonal_eq _ (aux _ _ _ horizontal_eq _ (aux _ _ _ vertical_eq _ h))

end Bits
end LinkStones
