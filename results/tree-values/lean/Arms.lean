import Trees

/-! From an occupied branch, taking the center exposes all its direct
leaves. Until then the remaining tips are ordinary free choices. -/
namespace StoneValues.Trees
open Graph Node Classical
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p q : SetOf (Node l w)}

theorem saw {E : Graph V} {p : SetOf V} {x y : V} (e : E x y)
    (a : p y) : ¬E.Hidden p x := fun h => h.2 ⟨y,a,e⟩

theorem sun_free (h : p hub) (i : Fin l) (v : ¬p (sun i)) :
    (link l w).Free p (sun i) := by
  refine ⟨⟨v,hub,h,.inl rfl⟩,?_⟩
  intro y a u
  have e := (sun_link y i).mp (((simple l w).2 _ _).mp a)
  exact u.1 (e ▸ h)

theorem tip_free {i : Fin n} (h : p (branch i)) (j : Fin (w i)) (v : ¬p (tip i j)) :
    (link l w).Free p (tip i j) := by
  refine ⟨⟨v,branch i,h,.inl rfl⟩,?_⟩
  intro y a u
  have e := (tip_link y i j).mp (((simple l w).2 _ _).mp a)
  exact u.1 (e ▸ h)

theorem hub_low (h : p hub) (e : ∀ i, ¬p (sun i)) :
    l≤(link l w).score p :=
  lower (fun i => sun i) (by intro i j u; cases u; rfl) (fun i => sun_free h i (e i))

theorem center (l : Nat) (w : Fin n → Nat) :
    l≤(link l w).score (single hub) :=
  hub_low rfl (by simp [single])

theorem exit_high (m : (link l w).Move p q) (a : ¬p hub)
    (h : ∀ i, ¬p (sun i)) (f : q hub) : l≤(link l w).score q := by
  apply hub_low f
  intro i
  apply untouched m
  refine ⟨h i,?_⟩
  rintro ⟨v,b,c⟩
  exact a (((sun_link _ _).mp c) ▸ b)

def tips (i : Fin n) (p : SetOf (Node l w)) (v : Node l w) :=
  ¬p v ∧ ∃ j, v=tip i j

theorem fork (i : Fin n) (p : SetOf (Node l w)) (small : w i<l)
    (b : p (branch i)) (shape : ∀ v, p v → v=branch i ∨ ∃ j, v=tip i j) :
    (link l w).score p=size (tips i p) := by
  let all : SetOf (Node l w) := fun x => ∃ j, tip i j=x
  have bound : size (tips i p)≤w i := by
    have u : size all=w i := named (fun j => tip i j)
      (by intro j k f; simpa using f) (fun _ => Iff.rfl)
    rw [←u]
    exact monotone (by rintro _ ⟨_,j,rfl⟩; exact ⟨j,rfl⟩)
  apply quiet
  · rintro v ⟨u,j,rfl⟩
    exact tip_free b j u
  · intro q m bad
    have h : q hub := by
      apply byContradiction
      intro no
      apply bad
      rintro v ⟨a,c⟩
      refine ⟨c,?_⟩
      obtain ⟨y,d,e⟩ := (m.2.2 v a c).2
      have f := ((simple l w).2 v y).mp e
      rcases shape y d with rfl|⟨j,rfl⟩
      · exact ((fork_link v i).mp f).resolve_left (fun t => no (t ▸ a))
      · have u := (tip_link v i j).mp f
        exact False.elim (c (u ▸ b))
    have x : ¬p hub := by intro t; simpa using shape _ t
    have y : ∀ j, ¬p (sun j) := by intro j t; simpa using shape _ t
    have s := exit_high m x y h
    omega

theorem opening_branch (l : Nat) (w : Fin n → Nat) (i : Fin n) (h : w i<l) :
    (link l w).score (single (branch i))=w i := by
  rw [fork i (single (branch i)) h rfl (by rintro v (a : v=branch i); exact .inl a)]
  apply named (fun j => tip i j)
  · intro j k f; simpa using f
  · intro v
    constructor
    · rintro ⟨_,j,e⟩; exact ⟨j,e.symm⟩
    · rintro ⟨j,rfl⟩; exact ⟨by simp [single],j,rfl⟩

end
end StoneValues.Trees
