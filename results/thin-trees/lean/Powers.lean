import Lengths
import BranchesOf

/-! Every possible reply value occurs exactly once on arms of doubling lengths. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

/-- A hub with paths of lengths 1, 2, 4, ... attached at that vertex. -/
inductive Recipe : {V : Type} → Graph V → V → Nat → Prop
  | seed : Recipe (fun _ _ : Fin 1 => False) 0 0
  | more {V : Type} {E : Graph V} {u : V} {d : Nat} :
      Recipe E u d → Recipe (appendArm E u (2^d)) (.inl u) (d+1)

def Perfect {V : Type} [Covered V] (E : Graph V) (u : V) (d : Nat) :=
  Recipe E u d ∧ Tree E ∧ left (single u)+1=2^d ∧
    size (E.Ready (single u))=d ∧ E.score (single u)+1=2^d

theorem powers (d : Nat) :
    ∃ (V : Type) (_ : Covered V) (E : Graph V) (u : V), Perfect E u d := by
  induction d with
  | zero =>
    let E : Graph (Fin 1) := fun _ _ => False
    have h : Tree E := by
      refine ⟨fun _ e => e,fun _ _ => Iff.rfl,?_,?_⟩
      · rintro S ⟨x,e⟩ _ y
        have : x=y := by omega
        exact this ▸ e
      · rintro S ⟨x,e⟩
        exact ⟨x,e,fun _ _ _ _ v => v.elim⟩
    have z : left (single (0 : Fin 1))=0 := zero.mpr (fun i v => v (show i=0 by omega))
    have r : size (E.Ready (single 0))=0 := zero.mpr (by rintro x ⟨_,y,_,a⟩; exact a)
    have a := bound E (single 0)
    exact ⟨_,finCovered 1,E,0,.seed,h,by omega,r,by omega⟩
  | succ d ih =>
    obtain ⟨V,c,E,u,y,h,l,r,a⟩ := ih
    have t : 0<2^d := by omega
    refine ⟨_,sumCover (2^d),appendArm E u (2^d),.inl u,.more y,add_tree h u _,?_,?_,?_⟩
    · rw [←initial_arm,split_left,Nat.pow_succ]
      omega
    · rw [split_ready E u t,r]
    · have e : E.score (single u)=left (single u) := by omega
      have z := tree_start rfl e
      rw [l] at z
      rw [z,Nat.pow_succ]
      omega

def Only {V : Type} [Covered V] (E : Graph V) (p : SetOf V) (n : Nat) :=
  ∃ q, E.Move p q ∧ E.score q=n ∧ ∀ r, E.Move p r → E.score r=n → r=q

theorem unique {V : Type} [Covered V] {E : Graph V} {u : V} {d : Nat}
    (h : Perfect E u d) (n : Nat) (a : n+1<2^d) : Only E (single u) n := by
  obtain ⟨_,_,_,r,v⟩ := h
  obtain ⟨q,t,s⟩ := (rule E (single u)).2 n (by omega)
  exact ⟨q,t,s,fun z m e => injective (r ▸ v) m t (e.trans s.symm)⟩

theorem menu (d : Nat) :
    ∃ (V : Type) (_ : Covered V) (E : Graph V) (u : V), Perfect E u d ∧
      ∀ n, n+1<2^d → Only E (single u) n := by
  obtain ⟨V,c,E,u,h⟩ := powers d
  exact ⟨V,c,E,u,h,unique h⟩

end
end StoneValues.Thin
