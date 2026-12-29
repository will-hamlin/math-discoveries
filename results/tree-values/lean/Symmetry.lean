import Labels

/-! Swapping equal-length branches preserves all legal moves. -/
namespace StoneValues
open Graph
noncomputable section

variable {V : Type} {E : Graph V} {p q : SetOf V}

structure Symmetry (E : Graph V) (f : V → V) : Prop where
  back : ∀ x, f (f x)=x
  edge : ∀ x y, E (f x) (f y) ↔ E x y

namespace Symmetry
variable {f : V → V}

theorem act (s : Symmetry E f) (p : SetOf V) : (p ∘ f) ∘ f=p := by
  funext x
  exact congrArg p (s.back x)

theorem respect (s : Symmetry E f) (m : E.Move p q) : E.Move (p ∘ f) (q ∘ f) := by
  refine ⟨fun x t => m.1 (f x) t,fun u => m.2.1 ?_,?_⟩
  · rw [←s.act p,←s.act q,u]
  · intro x a b
    obtain ⟨_,y,h,e⟩ := m.2.2 (f x) a b
    refine ⟨b,f y,?_,(s.edge _ _).mp ?_⟩
    · simp only [Function.comp_apply,s.back,h]
    · rw [s.back]
      exact e

variable [Covered V]

theorem same_score (s : Symmetry E f) (p : SetOf V) : E.score p=E.score (p ∘ f) := by
  induction h : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro u
      obtain ⟨q,m,e⟩ := (rule _ _).2 _ u
      have a := ih _ (h ▸ lowers m) q rfl
      exact changes (s.respect m) (a.symm.trans e)
    · apply Nat.le_of_not_gt
      intro u
      obtain ⟨q,m,e⟩ := (rule _ _).2 _ u
      have t := s.respect m
      rw [s.act p] at t
      have a := ih _ (h ▸ lowers t) (q ∘ f) rfl
      rw [s.act q] at a
      exact changes t (a.trans e)

theorem start (s : Symmetry E f) (x : V) :
    E.score (single x)=E.score (single (f x)) := by
  have v : single x ∘ f=single (f x) := by
    funext y
    apply propext
    change f y=x ↔ y=f x
    constructor
    · intro e; rw [←s.back y,e]
    · intro e; rw [e,s.back]
  exact (s.same_score _).trans (congrArg _ v)

end Symmetry

namespace Trees
open Node
variable {n l : Nat} {w : Fin n → Nat}

def mapArm (l : Nat) (w : Fin n → Nat) (f : Fin n → Fin n)
    (h : ∀ i, w (f i)=w i) : Node l w → Node l w
  | hub => hub
  | sun j => sun j
  | branch i => branch (f i)
  | tip i j => tip (f i) (Fin.cast (h i).symm j)

theorem map_ok (l : Nat) (w : Fin n → Nat) (f : Fin n → Fin n)
    (h : ∀ i, w (f i)=w i) (u : ∀ i, f (f i)=i) :
    Symmetry (link l w) (mapArm l w f h) := by
  have same (i j) : f i=f j ↔ i=j :=
    ⟨fun e => by rw [←u i,←u j,e],congrArg f⟩
  constructor
  · intro x
    cases x with
    | hub | sun => rfl
    | branch i => simp [mapArm,u]
    | tip i j =>
      simp only [mapArm]
      apply Node.tip.injEq _ _ _ _ |>.mpr
      have v {a b : Nat} (e : a=b) (j : Fin a) : HEq (Fin.cast e j) j := by
        cases e
        rfl
      exact ⟨u i,by simp only [Fin.cast_cast]; exact v _ _⟩
  · intro x y
    cases x <;> cases y <;> simp [link,mapArm,parent,same]

theorem twins (l : Nat) (w : Fin n → Nat) (i j : Fin n) (h : w i=w j) :
    (link l w).score (single (branch i))=(link l w).score (single (branch j)) := by
  let f := fun r => if r=i then j else if r=j then i else r
  have u (r : Fin n) : f (f r)=r := by
    unfold f
    by_cases p : r=i
    · subst r; by_cases e : j=i <;> simp [e]
    · by_cases q : r=j
      · subst r; simp [p]
      · simp [p,q]
  have v (r : Fin n) : w (f r)=w r := by
    unfold f
    split
    · next e => rw [e,h]
    · split
      · next e => rw [e,h]
      · rfl
  have t := (map_ok l w f v u).start (branch i)
  simpa [mapArm,f] using t

end Trees
end
end StoneValues
