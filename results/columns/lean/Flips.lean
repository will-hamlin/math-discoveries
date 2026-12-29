import Line4Rule
import SquareRule
import DiamondRule
import CompleteRule
import StartList

/-! Along a four-site column add 1--4, then 1--3, then 2--4.
With one such modification repeated in every column, three consecutive
changes of winner are possible for infinitely many lengths. -/
namespace Chain
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem wiring :
    Line4.graph = [2,5,10,4] ∧
    Square.graph = [10,5,10,5] ∧
    Diamond.graph = [14,5,11,5] ∧
    Complete.graph = [14,13,11,7] := by decide

def Triple (n : Nat) : Prop :=
  First Line4.graph n ∧ ¬First Square.graph n ∧
    First Diamond.graph n ∧ ¬ First Complete.graph n

theorem triple_iff (n : Nat) :
    Triple n ↔ n % 5 = 3 ∧ n % 7 ≠ 3 := by
  rw [Triple,Line4.winner,Square.winner,Diamond.winner,Complete.winner]
  omega

theorem six_lengths (n : Nat) :
    Triple n ↔ n % 35 = 8 ∨ n % 35 = 13 ∨ n % 35 = 18 ∨
      n % 35 = 23 ∨ n % 35 = 28 ∨ n % 35 = 33 := by
  rw [triple_iff]
  have h := Nat.mod_lt n (by decide : 0 < 35)
  have a : n%35%5 = n%5 := Nat.mod_mod_of_dvd n (by decide)
  have b : n%35%7 = n%7 := Nat.mod_mod_of_dvd n (by decide)
  rw [← a,← b]
  omega

/-- No width exhibits the other alternation, second-first-second-first. -/
theorem all_flips (n : Nat) :
    ((First Line4.graph n ↔ ¬First Square.graph n) ∧
     (First Square.graph n ↔ ¬First Diamond.graph n) ∧
     (First Diamond.graph n ↔ ¬First Complete.graph n)) ↔ Triple n := by
  rw [Triple,Line4.winner,Square.winner,Diamond.winner,Complete.winner]
  omega

theorem smallest : Triple 8 ∧ ∀ n, Triple n → 8 ≤ n := by
  refine ⟨(triple_iff 8).mpr (by decide),?_⟩
  intro n h
  have := (six_lengths n).mp h
  have := Nat.mod_le n 35
  omega

/-- Each display list comes with its meaning as a statement about play. -/
def Exact (g : Graph) (n : Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ r x, (r+1,x+1) ∈ xs ↔ r < g.length ∧ x < n ∧ Losing g (single x r (n-1-x))

theorem eight :
    Exact Line4.graph 8 [(1,2),(1,7),(4,2),(4,7)] ∧
    Exact Square.graph 8 [] ∧
    Exact Diamond.graph 8
      [(1,4),(1,5),(2,1),(2,3),(2,6),(2,8),(3,4),(3,5),(4,1),(4,3),(4,6),(4,8)] ∧
    Exact Complete.graph 8 [] := by
  have a : startsIn Line4Scan 8 = [(1,2),(1,7),(4,2),(4,7)] := by decide
  have b : startsIn SquareScan 8 = [] := by decide
  have c : startsIn DiamondScan 8 =
      [(1,4),(1,5),(2,1),(2,3),(2,6),(2,8),(3,4),(3,5),(4,1),(4,3),(4,6),(4,8)] :=
    by decide
  have d : startsIn CompleteScan 8 = [] := by decide
  refine ⟨?_,?_,?_,?_⟩
  · rw [← a]
    exact start_list (a := Line4Scan) Line4.certified 8
  · rw [← b]
    exact start_list (a := SquareScan) Square.certified 8
  · rw [← c]
    exact start_list (a := DiamondScan) Diamond.certified 8
  · rw [← d]
    exact start_list (a := CompleteScan) Complete.certified 8

#print axioms wiring
#print axioms triple_iff
#print axioms six_lengths
#print axioms all_flips
#print axioms smallest
#print axioms eight

end Chain
