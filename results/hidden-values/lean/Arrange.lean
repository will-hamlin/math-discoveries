import Peel

/-! Reveal a prescribed number of bonuses and retain a chosen supply of free cards. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

theorem reveal (a : Independent E p) (h : PossibleSet E p s) {u : SetOf V}
    (l : sub u (E.Free p)) (b : 0<size s ∨ size u<size (E.Free p)) :
    ∃ q, E.Move p q ∧ gains E p q=s ∧ size (E.Free q)=size s+size u := by
  let choose := fun x => eligible E p s x ∧ ¬u x
  have rd : sub choose (E.Ready p) := fun _ t => t.1.1
  have all (y : V) (v : s y) : ∃ x, choose x ∧ E y x := by
    obtain ⟨x,k,f⟩ := h.2 y v
    exact ⟨x,⟨k,fun z => (l _ z).2 _ f (h.1 _ v)⟩,f⟩
  have exists_pick : ∃ x, choose x := by
    rcases b with n|n
    · obtain ⟨y,v⟩ := pos.mp n
      obtain ⟨x,e,_⟩ := all _ v
      exact ⟨_,e⟩
    · apply byContradiction
      intro no
      have ew : sub (E.Free p) u := by
        intro x f
        apply byContradiction; intro m
        exact no ⟨x,⟨f.1,fun _ t => (f.2 _ t.2 t.1).elim⟩,m⟩
      exact (Nat.not_lt.mpr (monotone ew)) n
  let q := take p choose
  have m : E.Move p q := can rd exists_pick
  have eq : gains E p q=s := by
    funext y; apply propext
    constructor
    · intro v
      obtain ⟨x,⟨g,z⟩,e⟩ := witness m v
      exact (g.resolve_left z).1.2 _ ⟨v.1,e⟩
    · intro v
      obtain ⟨x,k,e⟩ := all _ v
      exact ⟨h.1 _ v,fun w => w.2 ⟨x,.inr k,e⟩⟩
  refine ⟨_,m,eq,add (fun _ v t => disjoint (l _ t).1 (h.1 _ v)) ?_⟩
  intro y
  constructor
  · intro w
    by_cases t : E.Ready p y
    · right
      apply byContradiction; intro n
      apply w.1.1
      refine .inr ⟨⟨t,?_⟩,n⟩
      intro z v
      rw [←eq]
      exact ⟨v.1,w.2 z v.2⟩
    · left; rw [←eq]
      exact ⟨appears m w.1 t,disjoint w.1⟩
  · rintro (v|g)
    · exact newly a m _ (by rw [eq]; assumption)
    · exact keep m.1 (l y g) (fun t => (t.resolve_left (l y g).1.1).2 g)

theorem arrange (a : Peels E p) {d j : Nat} (dl : d≤size (E.Hidden p))
    (dj : d≤j) (jf : j≤size (E.Free p)) (b : 0<d ∨ j<size (E.Free p)) :
    ∃ q, E.Move p q ∧ size (E.Hidden q)=size (E.Hidden p)-d ∧ size (E.Free q)=j := by
  obtain ⟨s,h,ns⟩ := batch a d dl
  obtain ⟨u,l,nu⟩ := pick (P:=E.Free p) (show j-d≤size (E.Free p) by omega)
  obtain ⟨q,m,e,f⟩ := reveal a.1 h l (by omega)
  have t := left_over m
  rw [e] at t
  exact ⟨_,m,by omega,by omega⟩

end
end StoneValues.HiddenGame
