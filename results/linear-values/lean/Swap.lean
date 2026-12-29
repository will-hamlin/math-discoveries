import Align
import Region

/-! A swap of equally shaped siblings extends to a graph automorphism. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

namespace Roots
variable {V : Type} [Covered V] {F : Roots V} {o i j : V}

theorem ex_i (F : Roots V) (i j : V) : F.exchange i j i=j := by
  rw [exchange,if_pos rfl]

theorem ex_j (F : Roots V) (i j : V) : F.exchange i j j=i := by
  by_cases e : j=i
  · subst j; exact F.ex_i _ _
  · rw [exchange,if_neg e,if_pos rfl]

namespace Match

theorem lift (h : F.Match o i j) (x : V) :
    F.shape (F.exchange i j x)=F.shape x ∧
    F.parent (F.exchange i j x)=(F.parent x).map (F.exchange i j) ∧
    F.exchange i j (F.exchange i j x)=x := by
  have a : F.parent i=some o := h.left
  have b : F.parent j=some o := h.right
  have f := h.fixed o (Nat.le_refl _)
  by_cases s : x=i
  · subst x
    rw [ex_i,ex_j,a,b,Option.map_some,f]
    exact ⟨h.same.symm,rfl,rfl⟩
  by_cases t : x=j
  · subst x
    rw [ex_j,ex_i,a,b,Option.map_some,f]
    exact ⟨h.same,rfl,rfl⟩
  cases d : F.parent x with
  | none => simp [F.start_root i j s t d,d]
  | some p =>
    have e := h.lift p
    have r := F.align e.1.symm (x:=x) d
    let y := F.hop p (F.exchange i j p) x
    have eq : F.parent y=some (F.exchange i j p) := r.1
    have avoid : y≠i ∧ y≠j := by
      have k (z : F.parent y=some o) : y=x := by
        have l := Option.some.inj (eq.symm.trans z)
        simp only [y,f,show p=o by rw [←e.2.2,l,f],hop_self]
      exact ⟨fun u => s ((k ((congrArg F.parent u).trans a)).symm.trans u),
        fun u => t ((k ((congrArg F.parent u).trans b)).symm.trans u)⟩
    rw [F.down i j s t d]
    refine ⟨r.2.1,eq,?_⟩
    change F.exchange i j y=x
    rw [F.down i j avoid.1 avoid.2 eq,e.2.2]
    exact r.2.2
termination_by F.depth x
decreasing_by have := F.rises _ _ d; omega

theorem forward (h : F.Match o i j) {x y : V} (a : F.edges x y) :
    F.edges (F.exchange i j x) (F.exchange i j y) := by
  rcases a with e|e
  · left; rw [(h.lift x).2.1,e]; rfl
  · right; rw [(h.lift y).2.1,e]; rfl

theorem embedded (h : F.Match o i j) : Embed F.edges F.edges (F.exchange i j) := by
  constructor
  · intro x y e
    rw [←(h.lift x).2.2,←(h.lift y).2.2,e]
  · intro x y
    refine ⟨fun t => ?_,fun t => h.forward t⟩
    have f := h.forward t
    rwa [(h.lift x).2.2,(h.lift y).2.2] at f

theorem preserves (h : F.Match o i j) (p : SetOf V) (u : ∃ x, p x) :
    F.edges.score (push (F.exchange i j) p)=F.edges.score p := by
  have exp : Expensive F.edges (F.exchange i j) (F.edges.score p) := by
    intro _ _ _ _ no
    exact False.elim (no (fun x _ => ⟨_,(h.lift x).2.2⟩))
  have s := h.embedded.through exp p u
  omega

end Match
end Roots

end
end StoneValues.Linear.Wood
