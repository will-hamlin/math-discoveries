import Quiet
import Saturation

/-! A center with direct leaves, and branches indexed by i. Branch i
has one neighbor of the center and w(i) leaves on that neighbor. -/
namespace StoneValues
open Classical
noncomputable section

def RadiusTwo {V : Type} (E : Graph V) (o : V) :=
  ∀ v, v=o ∨ E v o ∨ ∃ u, E v u ∧ E u o

/-- In a finite undirected simple graph this property is equivalent
to being a forest. Any cycle would violate it on the cycle vertices. -/
def Forest {V : Type} (E : Graph V) :=
  ∀ S : SetOf V, (∃ v, S v) →
    ∃ v, S v ∧ ∀ a b, S a → S b → E v a → E v b → a=b

namespace Trees
open Graph

inductive Node (l : Nat) {n : Nat} (w : Fin n → Nat) where
  | hub
  | sun (i : Fin l)
  | branch (i : Fin n)
  | tip (i : Fin n) (j : Fin (w i))

open Node
variable {n l : Nat} {w : Fin n → Nat}

instance cover (l : Nat) {n : Nat} (w : Fin n → Nat) : Covered (Node l w) where
  nodes := hub ::
    ((List.finRange l).map sun ++ (List.finRange n).map branch ++
      (List.finRange n).flatMap (fun i => (List.finRange (w i)).map (tip i)))
  all := by
    intro v
    cases v with
    | tip i j =>
      apply List.mem_cons.mpr
      apply Or.inr
      apply List.mem_append.mpr
      apply Or.inr
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
    | _ => simp

def parent : Node l w → Option (Node l w)
  | hub => none
  | sun _ => some hub
  | branch _ => some hub
  | tip i _ => some (branch i)

def link (l : Nat) {n : Nat} (w : Fin n → Nat) : Graph (Node l w) :=
  fun x y => parent x=some y ∨ parent y=some x

theorem simple (l : Nat) (w : Fin n → Nat) :
    (∀ x, ¬link l w x x) ∧ (∀ x y, link l w x y ↔ link l w y x) := by
  constructor
  · intro x; cases x <;> simp [link,parent]
  · intro x y; exact or_comm

theorem radius (l : Nat) (w : Fin n → Nat) : RadiusTwo (link l w) hub := by
  intro v
  cases v with
  | hub => exact .inl rfl
  | sun i => exact .inr (.inl (.inl rfl))
  | branch i => exact .inr (.inl (.inl rfl))
  | tip i j => exact .inr (.inr ⟨branch i,.inl rfl,.inl rfl⟩)

theorem sun_link (x : Node l w) (i : Fin l) : link l w (sun i) x ↔ x=hub := by
  cases x <;> simp [link,parent]

theorem tip_link (x : Node l w) (i : Fin n) (j : Fin (w i)) :
    link l w (tip i j) x ↔ x=branch i := by
  cases x <;> simp [link,parent,eq_comm]

theorem fork_link (x : Node l w) (i : Fin n) :
    link l w (branch i) x ↔ x=hub ∨ ∃ j, x=tip i j := by
  cases x with
  | tip k z =>
    by_cases h : k=i
    · subst k; simp [link,parent]
    · simp [link,parent,h]
  | _ => simp [link,parent]

theorem forest (l : Nat) (w : Fin n → Nat) : Forest (link l w) := by
  intro S h
  by_cases a : ∃ i j, S (tip i j)
  · obtain ⟨i,j,f⟩ := a
    exact ⟨tip i j,f,fun x y _ _ hx hy =>
      ((tip_link x _ _).mp hx).trans ((tip_link y _ _).mp hy).symm⟩
  by_cases b : ∃ i, S (sun i)
  · obtain ⟨i,f⟩ := b
    exact ⟨sun i,f,fun x y _ _ hx hy =>
      ((sun_link x _).mp hx).trans ((sun_link y _).mp hy).symm⟩
  by_cases c : ∃ i, S (branch i)
  · obtain ⟨i,f⟩ := c
    have one (v) (s : S v) (g : link l w (branch i) v) : v=hub := by
      rcases (fork_link _ _).mp g with r|⟨j,rfl⟩
      · exact r
      · exact False.elim (a ⟨_,_,s⟩)
    exact ⟨_,f,fun x y sx sy hx hy => (one x sx hx).trans (one y sy hy).symm⟩
  have only (v) (s : S v) : v=hub := by
    cases v with
    | hub => rfl
    | tip i j => exact False.elim (a ⟨i,j,s⟩)
    | sun i => exact False.elim (b ⟨i,s⟩)
    | branch i => exact False.elim (c ⟨i,s⟩)
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv,fun x y sx sy _ _ => (only x sx).trans (only y sy).symm⟩

end Trees
end
end StoneValues
