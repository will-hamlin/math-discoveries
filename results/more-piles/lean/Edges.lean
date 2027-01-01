import Cover
namespace Caps.Check
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def edge (k : Nat) (w : Board) : Bool :=
  (List.range 6).all (fun p =>
    decide ((w.sum≤2*k → cell k w p 5=cell k w p 3+2) ∧
      (p≤2 → high w≤2 → p+w.sum≤2+2*k →
        cell k w p 4=cell k w p 2+2 ∧ cell k w p 5=cell k w p 3+2) ∧
      (p≤1 → high w≤1 → p+w.sum≤2*k → cell k w p 3=cell k w p 1+2) ∧
      (p=0 → high w=0 → cell k w p 2=cell k w p 0+2)))

theorem all_edges (k : Nat) (hk : k=3 ∨ k=4) :
    (rows k).all (edge k)=true := by
  rcases hk with rfl|rfl <;> decide +kernel

theorem edge_rule {k : Nat} (hk : k=3 ∨ k=4) (w : Board) (p : Nat)
    (h : w∈rows k) (hp : p≤5) :
    (w.sum≤2*k → cell k w p 5=cell k w p 3+2) ∧
    (p≤2 → high w≤2 → p+w.sum≤2+2*k →
      cell k w p 4=cell k w p 2+2 ∧ cell k w p 5=cell k w p 3+2) ∧
    (p≤1 → high w≤1 → p+w.sum≤2*k → cell k w p 3=cell k w p 1+2) ∧
    (p=0 → high w=0 → cell k w p 2=cell k w p 0+2) := by
  have h := List.all_eq_true.mp (all_edges k hk) w h
  unfold edge at h
  exact of_decide_eq_true (List.all_eq_true.mp h p (List.mem_range.mpr (by omega)))

end Caps.Check
