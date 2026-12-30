import Atlas
import Correct
import Edge

/-! The four-pile exception, every response and the unbounded family. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def base4 : List Nat := [15,38,56,64]
def face (p : Quad) := [15-p.1,38-p.2.1,56-p.2.2.1,64-p.2.2.2]
def corners : List Quad := (0,0,0,0)::deltas

theorem value4 : g base4=15 := by
  have f : query planes (index 15 38 56 64)=15 := by decide +kernel
  have h := answer start checked_planes (show Board 15 38 56 64 by unfold Board; decide)
    (by rw [f]; decide)
  exact h.trans (by rw [f])

theorem parity_fails : g [23,56,67,93]=15 := by
  have f : query planes (index 23 56 67 93)=15 := by decide +kernel
  have h := answer start checked_planes (show Board 23 56 67 93 by unfold Board; decide)
    (by rw [f]; decide)
  exact h.trans (by rw [f])

theorem all_scores :
    corners.map (fun p => g (face p)) =
    [15,0,14,13,10,8,3,12,2,4,11,1,7,9,5,6] := by
  rw [← corner_scores]
  apply List.map_congr_left
  rintro ⟨a,b,c,d⟩ l
  have t : corners.all (fun p => decide (query planes (corner p)<16))=true := by decide +kernel
  have k : query planes (corner (a,b,c,d))<16 := of_decide_eq_true (List.all_eq_true.mp t _ l)
  have h : a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 := by
    rw [corners,List.mem_cons] at l
    rcases l with e|e
    · simp at e; omega
    · have := delta_iff.mp e; omega
  have e : corner (a,b,c,d)=index (15-a) (38-b) (56-c) (64-d) := by
    simp only [corner,index,addr]; omega
  rw [e] at k ⊢
  exact (answer start checked_planes (by unfold Board; omega) k).trans (Nat.zero_add _)

def secondFace (p : Quad) := [23-p.1,56-p.2.1,67-p.2.2.1,93-p.2.2.2]
def secondIndex (p : Quad) := index (23-p.1) (56-p.2.1) (67-p.2.2.1) (93-p.2.2.2)

theorem second_scores :
    corners.map (fun p => g (secondFace p)) =
    [15,1,11,2,7,10,8,3,14,13,9,5,4,0,6,12] := by
  have data : corners.map (fun p => query planes (secondIndex p)) =
      [15,1,11,2,7,10,8,3,14,13,9,5,4,0,6,12] := by decide +kernel
  rw [← data]
  apply List.map_congr_left
  intro p l
  have t : corners.all (fun p => decide (query planes (secondIndex p)<16))=true := by decide +kernel
  have k : query planes (secondIndex p)<16 := of_decide_eq_true (List.all_eq_true.mp t _ l)
  unfold secondIndex at k ⊢
  exact (answer start checked_planes (by unfold Board; omega) k).trans (Nat.zero_add _)

theorem distinct_scores :
    (corners.map (fun p => g (face p))).Nodup ∧
    (corners.map (fun p => g (secondFace p))).Nodup := by
  rw [all_scores,second_scores]
  decide +kernel

theorem seven_answers :
    Step base4 [15,38,55,63] ∧ g [15,38,55,63]=7 ∧
    Step [23,56,67,93] [23,56,66,93] ∧ g [23,56,66,93]=7 := by
  have h := congrArg (fun s : List Nat => s[12]?) all_scores
  have t := congrArg (fun s : List Nat => s[4]?) second_scores
  change some (g [15,38,55,63])=some 7 at h
  change some (g [23,56,66,93])=some 7 at t
  exact ⟨.tail (.tail (.both .head)),Option.some.inj h,.tail (.tail .head),Option.some.inj t⟩

/-- Larger counterexamples. The last four list entries still contain
the original obstruction. Every new pile is larger than all earlier
ones combined. -/
def extend4 : Nat → List Nat
  | 0 => base4
  | k+1 => ((extend4 k).sum+1)::extend4 k

theorem infinite_family (k : Nat) :
    (extend4 k).length=k+4 ∧ (extend4 k).drop k=base4 ∧
    odds (extend4 k)=1 ∧ g (extend4 k)+1=2^(k+4) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,by rw [extend4,value4]⟩
  | succ k ih =>
    have a := counts (extend4 k)
    have b := exact_tail (n:=(extend4 k).sum+1) ih.2.2.1 (by omega)
    rw [extend4,List.length_cons,List.drop_succ_cons,odds,
        show k+1+4=k+4+1 by omega, Nat.pow_succ]
    exact ⟨by omega,ih.2.1,by omega,by omega⟩

/-- Even the condition that just one pile be odd can fail for every
number of piles from four on. Choose the larger label of each pair. -/
theorem many_odd (k : Nat) :
    ∃ x : List Nat, x.length=k+4 ∧ x.drop k=[23,56,67,93] ∧
      3≤odds x ∧ g x+1=2^(k+4) := by
  induction k with
  | zero =>
    exact ⟨[23,56,67,93],rfl,rfl,by decide,by rw [parity_fails]⟩
  | succ k ih =>
    obtain ⟨x,l,t,o,f⟩ := ih
    have b : ∃ n, g (n::x)=2*g x+1 := by
      rcases pair x (x.sum+1) (by omega) with h|h
      · exact ⟨_,h.2⟩
      · exact ⟨_,h.2⟩
    obtain ⟨n,h⟩ := b
    refine ⟨n::x,by simp only [List.length_cons]; omega,t,by rw [odds]; omega,?_⟩
    rw [show k+1+4=k+4+1 by omega,Nat.pow_succ]
    omega

end
end PileCodes
