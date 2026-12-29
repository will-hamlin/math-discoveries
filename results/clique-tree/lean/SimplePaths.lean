import Reroot
import MatchTest

/-! A formulation in terms of ordinary simple paths. -/
namespace Rooms
noncomputable section
variable {n m k : Nat} {E : Graph n} {r v p : Fin n}

namespace Matching
variable (M : Matching E)

/-- Walk from v along edges, visiting only free vertices after v. -/
def Follows (v : Fin n) : List (Fin n) → Prop
  | [] => True
  | w::xs => E v w ∧ M.Free w ∧ Follows w xs

/-- A simple path with k further vertices, all free. -/
def ExtendsBy (v : Fin n) (k : Nat) : Prop :=
  ∃ xs, xs.length = k ∧ (v::xs).Nodup ∧ M.Follows v xs

/-- At a covered vertex demand a witness. At a free vertex forbid one. -/
def Test (m : Nat) := ∀ v, M.ExtendsBy v (m-1) ↔ M.mate v ≠ v

theorem run_of_list {xs : List (Fin n)} (h : M.Follows v xs)
    (hd : (v::xs).Nodup) (hp : p ∉ xs) : M.Run v p xs.length := by
  induction xs generalizing v p with
  | nil => trivial
  | cons w xs ih =>
    obtain ⟨he,hf,ht⟩ := h
    obtain ⟨hv,hd⟩ := List.nodup_cons.mp hd
    have hn : w ≠ p := by
      intro e
      exact hp (List.mem_cons.mpr (Or.inl e.symm))
    exact ⟨w,⟨he,hn⟩,hf,ih ht hd (fun h => hv (List.mem_cons.mpr (Or.inr h)))⟩

/-- Nonbacktracking walks move to strictly smaller heights in the
parent array rooted at their start. -/
theorem list_of_run (T : Rooting E r) (h : M.Run v (T.parent v) k) :
    ∃ xs, xs.length = k ∧ (v::xs).Nodup ∧ M.Follows v xs ∧
      ∀ w ∈ xs, T.height w < T.height v := by
  induction k generalizing v with
  | zero => exact ⟨[],rfl,by simp,trivial,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw,hf,hr⟩ := h
    have hc := T.is_child.mpr hw
    have hl := T.lower hc
    have hr' : M.Run w (T.parent w) k := by rw [hc.2]; exact hr
    obtain ⟨xs,hx,hd,ht,hlo⟩ := ih hr'
    have less (y) (hy : y ∈ w::xs) : T.height y < T.height v := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hl
      · exact Nat.lt_trans (hlo y hy) hl
    have hne : v ∉ w::xs := fun hv => Nat.lt_irrefl _ (less v hv)
    exact ⟨w::xs,by simp [hx],List.nodup_cons.mpr ⟨hne,hd⟩,⟨hw.1,hf,ht⟩,less⟩

theorem test_iff (A : Roots E) : M.Test m ↔ M.Good m := by
  have eq (v : Fin n) : M.ExtendsBy v (m-1) ↔ M.Run v v (m-1) := by
    constructor
    · rintro ⟨xs,hx,hd,hf⟩
      rw [← hx]
      exact M.run_of_list hf hd (List.nodup_cons.mp hd).1
    · intro h
      have hr : M.Run v ((A v).parent v) (m-1) := by rw [(A v).fixed]; exact h
      obtain ⟨xs,hx,hd,hf,_⟩ := M.list_of_run (A v) hr
      exact ⟨xs,hx,hd,hf⟩
  simp only [Test,Good,eq,Free,ne_eq]

end Matching

/-- Given any one rooted description of the finite tree, the second player
wins iff there is a matching satisfying the simple-path test. Its edges
are forced. -/
theorem matching_theorem (T : Rooting E r) (hm : 0 < m) :
    (¬ First E m ↔ ∃ M : Matching E, M.Test m) ∧
    (∀ M N : Matching E, M.Test m → N.Test m → M.mate = N.mate) := by
  constructor
  · rw [pairing_test T.allRoots hm]
    simp only [Matching.test_iff _ T.allRoots]
  · intro M N hM hN
    exact pairing_unique T.allRoots hm ((M.test_iff T.allRoots).mp hM) ((N.test_iff T.allRoots).mp hN)

end
end Rooms
