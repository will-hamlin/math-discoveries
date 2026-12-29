import Edges

/-! A matching that meets all m-vertex paths and whose every covered
vertex starts such a path with its other m-1 vertices free. -/
namespace Rooms
noncomputable section
open Roots
variable {n m : Nat} {E : Graph n} {v p w : Fin n}

structure Matching (E : Graph n) where
  mate : Fin n → Fin n
  invol : ∀ v, mate (mate v) = v
  edge : ∀ v, mate v ≠ v → E v (mate v)

namespace Matching

variable (M : Matching E)

def Free (v : Fin n) := M.mate v = v

/-- k further free vertices, with immediate reversals forbidden.
In a tree a nonbacktracking walk is a simple path. The dummy previous
room at the start is the current room itself. -/
def Run (v p : Fin n) : Nat → Prop
  | 0 => True
  | k+1 => ∃ w, Side E v p w ∧ M.Free w ∧ Run w v k

def Good (m : Nat) : Prop :=
  ∀ v, M.Run v v (m-1) ↔ ¬ M.Free v

theorem reverse : M.mate v = w ↔ M.mate w = v := by
  constructor
  · rintro rfl
    exact M.invol v
  · rintro rfl
    exact M.invol w

theorem runs (A : Roots E) {k : Nat} (h : M.Run v p k) : M.Run v v k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨w,hw,hf,hr⟩ := h
    exact ⟨w,A.full hw.1,hf,hr⟩

theorem skip_mate {k : Nat} (h : M.Run v v k) : M.Run v (M.mate v) k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨w,hw,hf,hr⟩ := h
    have hne : w ≠ M.mate v := by
      intro he
      have eq := M.reverse.mp he.symm
      exact hw.2 (Eq.trans (Eq.symm hf) eq)
    exact ⟨w,⟨hw.1,hne⟩,hf,hr⟩

end Matching

namespace Roots
variable (A : Roots E) (M : Matching E)

/-- In the absence of an opening of score one, a directed score of one
necessarily receives a one in return. -/
def Safe (m : Nat) := ∀ v, A.sent m v v ≠ 1

theorem safe_iff (hm : 0 < m) : A.Safe m ↔ ¬ First E m := by
  rw [tree_winner A hm]
  exact not_exists.symm

theorem reciprocal (hm : 0 < m) (hs : A.Safe m) (he : E v w)
    (h : A.sent m v w = 1) : A.sent m w v = 1 := by
  have hle := A.monotone m (Or.inl he)
  have hne := hs v
  have hz : A.sent m v v = 0 := by omega
  obtain ⟨y,hy,hy1⟩ := (A.zero hm (Or.inr rfl)).mp hz
  by_cases e : y = w
  · exact e ▸ hy1
  · have hz' := (A.zero hm (Or.inl he)).mpr ⟨y,⟨hy.1,e⟩,hy1⟩
    omega

theorem determines (hm : 0 < m) (hs : A.Safe m) (he : E v w)
    (hy : E v p) (h : A.sent m w v = 1) (h' : A.sent m p v = 1) : p = w := by
  by_cases e : p = w
  · exact e
  · have hu := A.reciprocal hm hs (A.symmetric he) h
    have hz := (A.zero hm (Or.inl he)).mpr ⟨p,⟨hy,e⟩,h'⟩
    omega

/-- The matching edge from v, if any, is the neighbor sending a one. -/
def Natural (m : Nat) (M : Matching E) : Prop :=
  ∀ v w, E v w → (M.mate v = w ↔ A.sent m w v = 1)

theorem matching_exists (hm : 0 < m) (hs : A.Safe m) :
    ∃ M, A.Natural m M := by
  have ex (v : Fin n) : ∃ u, (u = v ↔ A.sent m v v ≠ 0) ∧
      (u ≠ v → E v u ∧ A.sent m u v = 1) := by
    by_cases hv : A.sent m v v = 0
    · obtain ⟨u,hu,he⟩ := (A.zero hm (Or.inr rfl)).mp hv
      exact ⟨u,iff_of_false hu.2 (fun hn => hn hv),fun _ => ⟨hu.1,he⟩⟩
    · exact ⟨v,iff_of_true rfl hv,fun h => False.elim (h rfl)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
  have eq (v w) (hw : E v w) : f v = w ↔ A.sent m w v = 1 := by
    constructor
    · rintro rfl
      exact ((hf v).2 (A.ne hw).symm).2
    · intro h
      have hv := (A.zero hm (Or.inr rfl)).mpr ⟨w,A.full hw,h⟩
      have hu := (hf v).2 (fun e => ((hf v).1.mp e) hv)
      exact A.determines hm hs hw hu.1 h hu.2
  have invol (v) : f (f v) = v := by
    by_cases hv : f v = v
    · rw [hv,hv]
    · have he := (hf v).2 hv
      exact (eq _ _ (A.symmetric he.1)).mpr
        (A.reciprocal hm hs (A.symmetric he.1) he.2)
  exact ⟨⟨f,invol,fun v hv => ((hf v).2 hv).1⟩,eq⟩

theorem natural_free (hm : 0 < m) (hM : A.Natural m M) :
    M.Free v ↔ A.sent m v v ≠ 0 := by
  constructor
  · intro hf hz
    obtain ⟨w,hw,he⟩ := (A.zero hm (Or.inr rfl)).mp hz
    exact hw.2 (((hM v w hw.1).mpr he).symm.trans hf)
  · intro hn
    apply Classical.byContradiction
    intro h
    have he := M.edge v h
    exact hn ((A.zero hm (Or.inr rfl)).mpr ⟨_,A.full he,(hM v _ he).mp rfl⟩)

end Roots
end
end Rooms
