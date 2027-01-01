import Cells

namespace Caps.Check
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev Small (k : Nat) (x : Board) : Prop :=
  x.sum≤2*k ∨ x.sum≤2*k+1 ∧ high x≤1

theorem closed_rows (k : Nat) (hk : k=3 ∨ k=4) :
    (rows k).all (fun x => (List.range 10).all (fun n =>
      decide (0<n → (∀ i∈x,n≤i) → Small k (n::x) → n::x ∈ rows k)))=true := by
  rcases hk with rfl|rfl <;> decide +kernel

theorem cover {k : Nat} (hk : k=3 ∨ k=4) (x : Board) (h : Small k x)
    (n : ∀ i∈x,0<i) (s : x.Pairwise (·≤·)) : x ∈ rows k := by
  induction x with
  | nil => rcases hk with rfl|rfl <;> decide +kernel
  | cons i x ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp s
    have v := h
    simp only [Small,List.sum_cons,high] at v
    have t := ih (by unfold Small;omega) (fun j l => n j (List.mem_cons_of_mem i l)) b
    have q := List.all_eq_true.mp (closed_rows k hk) x t
    have r := List.all_eq_true.mp q i (List.mem_range.mpr (by omega))
    exact of_decide_eq_true r (n i (by simp)) a h

theorem insert_sorted (n : Nat) (x : Board) (h : x.Pairwise (·≤·)) :
    (insertSize n x).Pairwise (·≤·) := by
  induction x with
  | nil => simp [insertSize]
  | cons i x ih =>
    obtain ⟨p,r⟩ := List.pairwise_cons.mp h
    rw [insertSize];split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro j l
      rcases List.mem_cons.mp l with rfl|q
      · omega
      · have := p j q;omega
    · refine List.pairwise_cons.mpr ⟨?_,ih r⟩
      intro j l
      rcases List.mem_cons.mp ((insert_perm n x).mem_iff.mp l) with rfl|q
      · omega
      · exact p j q

theorem covered {k : Nat} (hk : k=3 ∨ k=4) (x : Board) (h : Small k x) :
    canon x ∈ rows k := by
  apply cover hk
  · have := canon_size x;unfold Small at *;omega
  · intro i l
    exact of_decide_eq_true (List.mem_filter.mp ((canon_perm x).mem_iff.mp l)).2
  · clear h
    induction x with
    | nil => exact .nil
    | cons i x ih =>
      rw [canon];split
      · exact ih
      · exact insert_sorted _ _ ih

theorem closed_moves (k : Nat) (hk : k=3 ∨ k=4) :
    (rows k).all (fun x => (choices x).all (fun z => decide (z.1∈rows k)))=true := by
  rcases hk with rfl|rfl <;> decide +kernel

end Caps.Check
