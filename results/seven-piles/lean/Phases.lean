import Fold
import Box

namespace Seven
set_option maxHeartbeats 1200000

theorem local_check (r : Row) : check r = true := by
  rw [same_test]
  exact box (cap _) (cap _) (cap _) (cap _) (cap _)

theorem absent {r : Row} (t : tag r = 0) :
    (∃ m ∈ single, ends r m ≠ 0) ∨
      ((∃ m ∈ double, ends r m = 1) ∧ (∃ m ∈ double, ends r m = 2)) := by
  have x := local_check r
  simpa only [check,rowCheck,t,if_true,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,bne_iff_ne,beq_iff_eq] using x

theorem present {r : Row} (t : tag r ≠ 0) :
    (∀ m ∈ single, ends r m = 0) ∧
    (∀ m ∈ double, ends r m = 0 ∨
        (ends r m = opposite (tag r) ∧ (tag r ≤ 2 ∨ parallel m))) ∧
    ((∃ m ∈ double, ends r m ≠ 0) ∨
      tag r=1 ∧ r.b%2=0 ∧ r.d%2=0 ∨ 3 ≤ tag r ∧ r.b=0 ∧ r.d=0) := by
  have x := local_check r
  simp only [check,rowCheck,if_neg t,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,List.all_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at x
  exact ⟨x.1.1,x.1.2,or_assoc.mp x.2⟩

def base (r : Row) : Row := ⟨r.a,0,r.c,0,r.e⟩
def first (r : Row) := loss (board (base r) (mass (base r)-3))

def wants (r : Row) (f : Nat) : Prop :=
  (tag r=1 ∧ f%2=0) ∨ (tag r=2 ∧ f%2=1) ∨
  (tag r=3 ∧ (first r ↔ f%2=0)) ∨ (tag r=4 ∧ (first r ↔ f%2=1))

theorem bound (r : Row) : tag r ≤ 4 := by
  unfold tag
  split <;> (try split) <;> (try split) <;> omega

theorem flip {r : Row} (t : tag r ≠ 0) {f : Nat} (pos : 1 ≤ f) :
    wants r (f-1) ↔ ¬ wants r f := by
  have b := bound r
  rcases (show tag r=1 ∨ tag r=2 ∨ tag r=3 ∨ tag r=4 by omega) with u|u|u|u <;>
    by_cases e : first r <;> simp [wants,u,e] <;> omega

theorem none {r : Row} (t : tag r=0) (f : Nat) : ¬ wants r f := by
  unfold wants
  omega

theorem against {r m : Row} (t : tag r ≠ 0) (v : ok r m) (p : m ∈ double)
    (w : ends r m ≠ 0) (f : Nat) : wants (sub r m) f ↔ ¬ wants r f := by
  obtain ⟨val,k⟩ := ((present t).2.1 m p).resolve_left w
  rw [ends,if_pos v] at val
  have h := bound r
  unfold opposite at val
  unfold wants
  rcases k with k|k
  · rcases (show tag r=1 ∨ tag r=2 by omega) with w|w <;>
      simp [w] at val <;> simp [w,val] <;> omega
  · have sameBase : base (sub r m) = base r := by
      rcases k with rfl|rfl <;> simp [base,sub]
    have sameFirst : first (sub r m) = first r := by unfold first; rw [sameBase]
    rw [sameFirst]
    rcases (show tag r=1 ∨ tag r=2 ∨ tag r=3 ∨ tag r=4 by omega) with w|w|w|w <;>
      simp [w] at val <;> by_cases a : first r <;> simp [w,val,a] <;> omega

theorem active {r m : Row} (h : ends r m ≠ 0) : ok r m ∧ tag (sub r m) ≠ 0 := by
  unfold ends at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

end Seven
