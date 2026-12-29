import Game

/-! Adjoin a unit chain to any game with a natural number decreasing at each move. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

structure Arena (X : Type) where
  move : X → X → Prop
  height : X → Nat
  down : ∀ {x y}, move x y → height y < height x

namespace Arena
variable {X : Type} (G : Arena X) {x y : X}

def number {X : Type} (G : Arena X) (x : X) : Nat :=
  mex (fun v => ∃ y, ∃ _h : G.move x y, number G y=v)
termination_by G.height x
decreasing_by exact G.down (by assumption)

def offers (x : X) (z : Nat) := ∃ y, G.move x y ∧ G.number y=z

theorem rating (x : X) :
    Mex (G.offers x) (G.number x) ∧ G.number x≤G.height x := by
  induction h : G.height x using Nat.strongRecOn generalizing x with
  | ind t ih =>
    have no : ¬G.offers x t := by
      rintro ⟨y,m,e⟩
      have d := G.down m
      have s := (ih (G.height y) (by omega) y rfl).2
      omega
    have v : G.number x=mex (G.offers x) := by
      rw [number]
      unfold offers
      simp
    rw [v]
    have u := spec no
    exact ⟨u,Nat.le_of_not_gt (fun a => no (u.2 _ a))⟩

theorem different (m : G.move x y) : G.number y≠G.number x :=
  fun e => (G.rating x).1.1 ⟨y,m,e⟩

/-- One move of G, one step down the chain, or both. -/
def extend : Arena (X × Nat) where
  height p := G.height p.1+p.2
  move p q := (G.move p.1 q.1 ∧ (p.2=q.2 ∨ p.2=q.2+1)) ∨
               (p.1=q.1 ∧ p.2=q.2+1)
  down := by
    rintro ⟨x,a⟩ ⟨y,b⟩ (⟨m,l⟩|⟨e,t⟩) <;> dsimp at *
    · have := G.down m; omega
    · subst y; omega

def row (x : X) (n : Nat) := G.extend.number (x,n)

theorem row_bound (x : X) (n : Nat) : G.row x n≤G.height x+n :=
  (G.extend.rating (x,n)).2

theorem straight (x : X) (n : Nat) : G.row x n ≠ G.row x (n+1) :=
  G.extend.different (x:=(x,n+1)) (y:=(x,n)) (.inr ⟨rfl,rfl⟩)

theorem side (m : G.move x y) (n : Nat) : G.row y n ≠ G.row x n :=
  G.extend.different (x:=(x,n)) (y:=(y,n)) (.inl ⟨m,.inl rfl⟩)

theorem cross (m : G.move x y) (n : Nat) : G.row y n ≠ G.row x (n+1) :=
  G.extend.different (x:=(x,n+1)) (y:=(y,n)) (.inl ⟨m,.inr rfl⟩)

end Arena

end
end StoneValues.Thin
