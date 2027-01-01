import Order

/-! A move of the first kind may be combined with a counter decrement.
A move of the second kind must be played alone. Spending one counter
without moving in the arena is always allowed when a counter remains. -/
namespace Pass
open Seven.Clock
set_option maxHeartbeats 900000

structure Arena (α : Type) where
  joint : α → α → Prop
  alone : α → α → Prop
  rank : α → Nat
  down : ∀ x y, joint x y ∨ alone x y → rank y < rank x

namespace Arena
variable {α : Type} (A : Arena α)

def go (x y : α × Nat) : Prop :=
  (x.1=y.1 ∧ x.2=y.2+1) ∨
  (A.joint x.1 y.1 ∧ (x.2=y.2 ∨ x.2=y.2+1)) ∨
  (A.alone x.1 y.1 ∧ x.2=y.2)

def size (x : α × Nat) := A.rank x.1 + x.2

theorem smaller (x y : α × Nat) (m : A.go x y) : A.size y < A.size x := by
  unfold size
  rcases m with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · rw [h]; omega
  · have := A.down _ _ (.inl h); omega
  · have := A.down _ _ (.inr h); omega

noncomputable def D (x : α) (n : Nat) := value A.go A.size A.smaller (x,n)

theorem limit (x : α) (n : Nat) : A.D x n ≤ A.rank x + n :=
  Nat.le_of_lt_succ (game A.go A.size A.smaller (x,n)).isLt

def opt (x : α) (n : Nat) (k : Nat) : Prop :=
  (∃ m, n=m+1 ∧ A.D x m=k) ∨
  (∃ y, A.joint x y ∧ (A.D y n=k ∨ ∃ m,n=m+1 ∧ A.D y m=k)) ∨
  (∃ y, A.alone x y ∧ A.D y n=k)

theorem law (x : α) (n : Nat) : Rule (A.opt x n) (A.D x n) := by
  have e : A.opt x n =
      (fun k => ∃ z, A.go (x,n) z ∧ value A.go A.size A.smaller z=k) := by
    funext k
    apply propext
    constructor
    · rintro (⟨m,rfl,h⟩ | ⟨y,l,h | ⟨m,rfl,h⟩⟩ | ⟨y,l,h⟩)
      · exact ⟨(x,m),.inl ⟨rfl,rfl⟩,h⟩
      · exact ⟨(y,n),.inr (.inl ⟨l,.inl rfl⟩),h⟩
      · exact ⟨(y,m),.inr (.inl ⟨l,.inr rfl⟩),h⟩
      · exact ⟨(y,n),.inr (.inr ⟨l,rfl⟩),h⟩
    · rintro ⟨⟨y,m⟩,hy,h⟩
      change A.D y m=k at h
      simp only [go] at hy
      rcases hy with ⟨rfl,rfl⟩ | ⟨l,rfl | rfl⟩ | ⟨l,rfl⟩
      · exact .inl ⟨m,rfl,h⟩
      · exact .inr (.inl ⟨y,l,.inl h⟩)
      · exact .inr (.inl ⟨y,l,.inr ⟨m,rfl,h⟩⟩)
      · exact .inr (.inr ⟨y,l,h⟩)
  rw [e]
  exact rule A.go A.size A.smaller (x,n)

noncomputable def duo (x : α) (m : Nat) := better (A.D x m) (A.D x (m+1))

def shifts (x : α) (m : Nat) := A.D x (m+2)=A.D x m+2
def pairs (x : α) (m : Nat) := A.duo x (m+2)=A.duo x m+2
def active (x : α) := ∃ y, A.joint x y ∨ A.alone x y

def outside (x : α) (m : Nat) (k : Nat) : Prop :=
  (∃ y, A.joint x y ∧ A.duo y m=k) ∨
  (∃ y, A.alone x y ∧ A.D y (m+1)=k)

theorem ext_best (x : α) (m : Nat) (h : A.active x) :
    ∃ k, Best (A.outside x m) k := by
  apply pickBest
  · obtain ⟨y,l|l⟩ := h
    · exact ⟨_,.inl ⟨y,l,rfl⟩⟩
    · exact ⟨_,.inr ⟨y,l,rfl⟩⟩
  · refine ⟨A.rank x+m+2,?_⟩
    rintro k (⟨y,j,rfl⟩ | ⟨y,j,rfl⟩)
    · have := A.down _ _ (.inl j)
      have := A.limit y m
      have := A.limit y (m+1)
      unfold duo
      have := eq_or (A.D y m) (A.D y (m+1))
      omega
    · have := A.down _ _ (.inr j)
      have := A.limit y (m+1)
      omega

theorem recur (x : α) (m k : Nat) (h : Best (A.outside x m) k) :
    A.D x (m+1)=better (A.D x m) k+1 := by
  apply best_eq (A.law x (m+1))
  constructor
  · rcases eq_or (A.D x m) k with e | e
    · exact .inl ⟨m,rfl,e.symm⟩
    rw [e]
    rcases h.1 with ⟨y,j,rfl⟩ | ⟨y,j,rfl⟩
    · refine .inr (.inl ⟨y,j,?_⟩)
      rcases eq_or (A.D y m) (A.D y (m+1)) with u|u
      · exact .inr ⟨m,rfl,u.symm⟩
      · exact .inl u.symm
    · exact .inr (.inr ⟨y,j,rfl⟩)
  · intro t q
    have w := wins (A.D x m) k
    rcases q with ⟨l,s,rfl⟩ | ⟨y,j,rfl | ⟨l,s,rfl⟩⟩ | ⟨y,j,rfl⟩
    · have := Nat.succ.inj s; subst l; exact w.1
    · exact trans w.2 (trans (h.2 _ (.inl ⟨y,j,rfl⟩)) (wins _ _).2)
    · have := Nat.succ.inj s; subst l
      exact trans w.2 (trans (h.2 _ (.inl ⟨y,j,rfl⟩)) (wins _ _).1)
    · exact trans w.2 (h.2 _ (.inr ⟨y,j,rfl⟩))

end Arena
end Pass
