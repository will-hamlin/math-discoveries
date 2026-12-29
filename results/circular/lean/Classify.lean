import Accept
import Rotation

/-! Assemble the nine ways the first and last column meet. The
only missing color for a singleton outer stone is the opposite outer
row. A middle stone or both outer stones reach the entire column. -/
open Chain
namespace Circular

def Matches (f p : Nat) := f = 7 ∧ fringe f p = 0 ∨
  f = 1 ∧ fringe f p = 0 ∨
  f = 1 ∧ fringe f p = 4 ∨
  f = 2 ∧ fringe f p = 0 ∨
  f = 3 ∧ fringe f p = 0 ∨
  f = 4 ∧ fringe f p = 0 ∨
  f = 4 ∧ fringe f p = 1 ∨
  f = 5 ∧ fringe f p = 0 ∨
  f = 6 ∧ fringe f p = 0

instance (f p : Nat) : Decidable (Matches f p) := by unfold Matches; infer_instance

theorem possibilities : ∀ f p : Fin 8, f.val ≠ 0 → Matches f.val p.val := by
  decide +kernel

structure Parts (a : Machine) : Prop where
  s70 : Case a 7 0
  s10 : Case a 1 0
  s14 : Case a 1 4
  s20 : Case a 2 0
  s30 : Case a 3 0
  s40 : Case a 4 0
  s41 : Case a 4 1
  s50 : Case a 5 0
  s60 : Case a 6 0

theorem endpoint {f : Nat} {xs : List Nat} (v : Valid (f::xs)) :
    back f xs < 8 := by
  have end_ok (p : Nat) (s : List Nat) (h : ∀ t ∈ p::s, t < 8) : back p s < 8 := by
    induction s generalizing p with
    | nil => exact h p List.mem_cons_self
    | cons x s ih => exact ih x (fun t ht => h _ (List.mem_cons_of_mem _ ht))
  exact end_ok f xs v.2.1

theorem certified {a : Machine} (s : Sink a) (c : Parts a) : Kernel (a.yes 0) := by
  intro xs v
  cases xs with
  | nil => exact (v.1 rfl).elim
  | cons f xs =>
    apply complete s v
    have g : Matches f (back f xs) :=
      possibilities ⟨f,v.2.1 _ List.mem_cons_self⟩ ⟨_,endpoint v⟩ v.1
    unfold Matches at g
    rcases g with e|e|e|e|e|e|e|e|e
    · rw [e.2,e.1]; exact c.s70
    · rw [e.2,e.1]; exact c.s10
    · rw [e.2,e.1]; exact c.s14
    · rw [e.2,e.1]; exact c.s20
    · rw [e.2,e.1]; exact c.s30
    · rw [e.2,e.1]; exact c.s40
    · rw [e.2,e.1]; exact c.s41
    · rw [e.2,e.1]; exact c.s50
    · rw [e.2,e.1]; exact c.s60

/-- Even if a word is stored with a blank first column, move the
cut to an occupied column before applying the test. -/
theorem strategy {a : Machine} (k : Kernel (a.yes 0)) {xs ys : List Nat}
    (v : Valid (ys ++ xs)) :
    (Loss (xs ++ ys) ↔ a.yes 0 (ys ++ xs)) ∧
    (∀ zs, Turn (ys ++ xs) zs → (Loss zs ↔ a.yes 0 zs)) := by
  exact ⟨(loss_swap ..).trans (k.correct v),fun _ u => k.correct (v.grow u)⟩

end Circular
