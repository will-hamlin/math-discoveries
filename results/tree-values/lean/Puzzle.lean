import Hinge
import Pair

/-! Two trees with the same number of vertices, differing in a single
leaf attachment. Whatever the parameter, exactly one dot wins. -/
namespace StoneValues.Trees
open Graph Node Pair
noncomputable section
variable {k l : Nat}

theorem west_value (a : 3≤k) (b : k<l) : (west k l).value=2 := by
  refine prescribed (l+1) (dent k) (by omega) ?_ _ (by omega) (by omega) ?_ ?_
  · intro i
    have := dent_le k i
    have := length_lt b i
    omega
  · intro i
    unfold dent stairs
    split <;> omega
  · intro x t h
    refine ⟨hinge a,?_⟩
    change 1=x
    omega

theorem misses (a : 3≤k) (b : k<l) (x : West k l) :
    (west k l).score (single x)≠k := by
  have h : 2≤l+1 := by omega
  unfold west
  cases x with
  | hub =>
    have u := center (l+1) (dent k)
    omega
  | sun i => rw [opening_direct _ _ h]; omega
  | branch i =>
    have u := length_lt b i
    have v := dent_le k i
    have t : stairs k i<k := by unfold stairs; omega
    rw [opening_branch _ _ i (by omega)]
    omega
  | tip i j => rw [opening_tip _ _ _ _ h]; split <;> omega

theorem puzzle (a : 3≤k) (b : k<l) (v : Sum (West k l) (East k l)) :
    Wins (west k l) (east k l) v ↔ v=.inr (branch (hinge a)) := by
  cases v with
  | inl x =>
    rw [left_wins,east,library (by omega) b]
    exact ⟨fun e => False.elim (misses a b x e),fun e => by cases e⟩
  | inr y =>
    rw [right_wins,west_value a b,Sum.inr.injEq]
    exact unique_branch b (by decide) (by omega) y

def choices (k l : Nat) :=
  size (fun _ : West k l => True)+size (fun _ : East k l => True)

theorem counted (a : 3≤k) (l : Nat) :
    choices k l=2*(1+l)+(k-1)*(k-1+3) := by
  unfold choices
  rw [same_size a l,←Nat.two_mul]
  exact order l k

theorem standard (a : 3≤k) : choices k (k+1)=(k+1)*(k+2) := by
  unfold choices
  rw [same_size a _,←Nat.two_mul]
  exact triangular _ (by omega)

theorem twenty :
    choices 3 4=20 ∧ ∀ v, Wins (west 3 4) (east 3 4) v ↔
      v=.inr (branch ⟨1,by decide⟩) :=
  ⟨counted (by decide : 3≤3) 4,puzzle (by decide) (by decide)⟩

theorem million :
    choices 998 1499=1000000 ∧ ∀ v, Wins (west 998 1499) (east 998 1499) v ↔
      v=.inr (branch ⟨1,by decide⟩) :=
  ⟨counted (by decide : 3≤998) 1499,puzzle (by decide) (by decide)⟩

end
end StoneValues.Trees
