import Moves

/-! A smaller parent at every positive label suffices to certify tree structure. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {n : Nat}

def Tree {V : Type} (E : Graph V) :=
  (∀ x, ¬E x x) ∧ (∀ x y, E x y ↔ E y x) ∧
  (∀ S : SetOf V, (∃ x, S x) → (∀ x y, S x → E x y → S y) → ∀ x, S x) ∧
  (∀ S : SetOf V, (∃ x, S x) → ∃ v, S v ∧ ∀ x y, S x → S y → E v x → E v y → x=y)

def Pattern (g : Rows n) : Prop :=
  (∀ x, x ∉ g x) ∧ (∀ x y, x ∈ g y ↔ y ∈ g x) ∧
  (∀ x, (g x).length≤3) ∧
  (∀ x, x.val≠0 → ∃ y, y ∈ g x ∧ y<x) ∧
  (∀ x y z, y ∈ g x → z ∈ g x → y<x → z<x → y=z)

theorem reach {g : Rows n} (h : Pattern g) {S : SetOf (Fin n)}
    (c : ∀ x y, S x → board g x y → S y) (i : Fin n) : ∃ j, j.val=0 ∧ (S i ↔ S j) := by
  induction eq : i.val using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases b : i.val=0
    · exact ⟨i,b,Iff.rfl⟩
    obtain ⟨y,l,r⟩ := h.2.2.2.1 i b
    obtain ⟨j,u,v⟩ := ih y.val (eq ▸ r) y rfl
    exact ⟨j,u,Iff.trans ⟨fun a => c i y a l,fun a => c y i a ((h.2.1 y i).mp l)⟩ v⟩

theorem shape {g : Rows n} (h : Pattern g) : Tree (board g) ∧ Bounded (board g) 3 := by
  have bound : Bounded (board g) 3 := by
    intro x
    apply Nat.le_trans _ (h.2.2.1 x)
    apply (clean _).length_le_of_subset
    exact fun {i} l => (h.2.1 x i).mp ((inside (P:=fun y => board g y x) (x:=i)).mp l)
  refine ⟨⟨h.1,fun x y => h.2.1 y x,?_,?_⟩,bound⟩
  · rintro S ⟨x,t⟩ c y
    obtain ⟨a,f,u⟩ := reach h c x
    obtain ⟨b,m,r⟩ := reach h c y
    have l : a=b := Fin.ext (f.trans m.symm)
    exact r.mpr (l ▸ u.mp t)
  · rintro S ⟨x,k⟩
    have max (a : Fin n) (p : S a) : ∃ v, S v ∧ ∀ b, S b → b≤v := by
      induction eq : n-a.val using Nat.strongRecOn generalizing a with
      | ind l ih =>
        by_cases e : ∀ b, S b → b≤a
        · exact ⟨a,p,e⟩
        · apply byContradiction; intro no; apply e; intro b t
          apply Classical.byContradiction; intro z
          exact no (ih (n-b.val) (by omega) b t rfl)
    obtain ⟨v,t,u⟩ := max x k
    refine ⟨v,t,fun i j a b y z => h.2.2.2.2 v i j y z ?_ ?_⟩
    · have l : i≠v := by intro f; subst i; exact h.1 v y
      have := u i a; omega
    · have l : j≠v := by intro f; subst j; exact h.1 v z
      have := u j b; omega

end
end StoneValues.Thin
