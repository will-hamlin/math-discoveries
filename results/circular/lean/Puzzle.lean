import Replies

/-! The last exception. Open on the top row. At width 24 there is
a unique winning pair. Three more columns require all three adjacent
squares. -/
namespace Circular

def Answer (t : Nat) (ys : List Nat) := Turn (atCut 0 (t+2)) ys ∧ Loss ys

set_option maxHeartbeats 0 in
private theorem here : ∀ a b c : Fin 8,
    (legal 1 a.val b.val c.val ∧ mark 21 a.val b.val c.val = true ↔
      a.val = 1 ∧ b.val = 1 ∧ c.val = 1) ∧
    (legal 1 a.val b.val c.val ∧ mark 24 a.val b.val c.val = true ↔
      a.val = 3 ∧ b.val = 1 ∧ c.val = 1) := by
  decide +kernel

theorem last_exception (k : Kernel (Cylinder.yes 0)) (ys : List Nat) :
    Answer 21 ys ↔ ys = after 21 1 1 1 := by
  rw [Answer,turns k (by decide)]
  constructor
  · rintro ⟨a,b,c,h,v,rfl⟩
    have e := (here ⟨a,h.1⟩ ⟨b,h.2.2.2.1⟩ ⟨c,h.2.2.2.2.2.1⟩).1.mp ⟨h,v⟩
    change a=1 ∧ b=1 ∧ c=1 at e
    rw [e.1,e.2.1,e.2.2]
  · rintro rfl
    have t := (here 1 1 1).1.mpr ⟨rfl,rfl,rfl⟩
    exact ⟨1,1,1,t.1,t.2,rfl⟩

theorem three_more (k : Kernel (Cylinder.yes 0)) (ys : List Nat) :
    Answer 24 ys ↔ ys = after 24 3 1 1 := by
  rw [Answer,turns k (by decide)]
  constructor
  · rintro ⟨a,b,c,h,v,rfl⟩
    have e := (here ⟨a,h.1⟩ ⟨b,h.2.2.2.1⟩ ⟨c,h.2.2.2.2.2.1⟩).2.mp ⟨h,v⟩
    change a=3 ∧ b=1 ∧ c=1 at e
    rw [e.1,e.2.1,e.2.2]
  · rintro rfl
    have t := (here 3 1 1).2.mpr ⟨rfl,rfl,rfl⟩
    exact ⟨3,1,1,t.1,t.2,rfl⟩

theorem puzzle (k : Kernel (Cylinder.yes 0)) (ys : List Nat) :
    ((Turn (atCut 0 23) ys ∧ Loss ys) ↔ ys = after 21 1 1 1) ∧
    ((Turn (atCut 0 26) ys ∧ Loss ys) ↔ ys = after 24 3 1 1) :=
  ⟨last_exception k ys,three_more k ys⟩

end Circular
