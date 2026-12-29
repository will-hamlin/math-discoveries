import OpeningMap

/-! The number of winning openings. Adding a column to width 5k+3
multiplies this number by exactly eight, even at k = 0. -/
namespace Strip.Scan
open scoped Classical

/-- Count the winning rows in each column of the board, then add. -/
noncomputable def openingCount (n : Nat) : Nat :=
  ((List.range n).map fun x =>
    ((List.range 4).filter fun r => decide (¬Wins (opening n x r))).length).sum

def perColumn (w c : Nat) : Nat :=
  ((List.range 4).filter fun r => rule w c r).length

def total (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w n + perColumn w ((n+1)%5)

theorem count_formula (n : Nat) : openingCount n = total (n%5) n := by
  have eq (x : Nat) (hx : x < n) :
      ((List.range 4).filter fun r => decide (¬Wins (opening n x r))).length =
        perColumn (n%5) ((x+1)%5) := by
    unfold perColumn
    apply congrArg List.length
    apply List.filter_congr
    intro r hr
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,all_openings n x r hx (List.mem_range.mp hr)])
  have aux (k : Nat) (h : k ≤ n) :
      ((List.range k).map fun x =>
        ((List.range 4).filter fun r => decide (¬Wins (opening n x r))).length).sum =
        total (n%5) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ (n := k),List.map_append,List.sum_append,ih (by omega),List.map_singleton,
        List.sum_singleton,eq k h,total]
  exact aux n (Nat.le_refl _)

theorem partial_block (w k j : Nat) :
    total w (5*k+j) = total w (5*k) + total w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,total,ih,total,
        show (5*k+j+1)%5 = (j+1)%5 by omega,Nat.add_assoc]

theorem whole_blocks (w k : Nat) : total w (5*k) = k * total w 5 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ 5 k,Nat.succ_mul k,partial_block,ih]

theorem counts (k : Nat) :
    openingCount (5*k) = 6*k ∧
    openingCount (5*k+1) = 8*k ∧
    openingCount (5*k+2) = 4*k ∧
    openingCount (5*k+3) = 2*(k+1) ∧
    openingCount (5*k+4) = 16*(k+1) := by
  have e (j : Nat) : (5*k+j)%5 = j%5 := by omega
  have a : (5*k)%5 = 0 := by omega
  simp only [count_formula,a,e,partial_block,whole_blocks]
  change k * 6 = 6*k ∧ k * 8 + 0 = 8*k ∧ k * 4 + 0 = 4*k ∧
    k * 2 + 2 = 2*(k+1) ∧ k * 16 + 16 = 16*(k+1)
  omega

theorem eightfold (k : Nat) : openingCount (5*k+4) = 8 * openingCount (5*k+3) := by
  obtain ⟨_,_,_,a,b⟩ := counts k
  omega

#print axioms eightfold

end Strip.Scan
