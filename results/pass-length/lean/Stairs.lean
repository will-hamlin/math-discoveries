import Height

namespace Pass.Stairs
open Seven.Clock
set_option maxHeartbeats 1400000

inductive Node where
  | row (h : Nat)
  | roof (h : Nat)
open Node

def ht : Node → Nat
  | row h => h
  | roof h => h+1

def lift : Node → Node → Prop
  | row h,y => 2≤h ∧ y=row (h-1)
  | roof _,_ => False

def plain : Node → Node → Prop
  | row h,y => h%2=1 ∧ y=row 0
  | roof h,y => y=row h

def stairs : Arena Node where
  joint := lift
  alone := plain
  rank := ht
  down := by
    intro x y t
    cases x with
    | row h =>
      simp only [lift,plain] at t
      rcases t with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp only [ht] <;> omega
    | roof h =>
      simp only [lift,plain,false_or] at t
      subst y; simp [ht]

noncomputable abbrev L (h n : Nat) := stairs.D (row h) n
noncomputable abbrev R (h n : Nat) := stairs.D (roof h) n

theorem zero (n : Nat) : L 0 n=n := stairs.still _ (stairs.dead _ rfl) n

theorem early (h : Nat) (k : h%2=1) : L h 0=1 := by
  have u : stairs.opt (row h) 0 0 := .inr (.inr ⟨row 0,⟨k,rfl⟩,zero 0⟩)
  apply best_eq (stairs.law _ _)
  exact ⟨u, fun j _ => by unfold beats; omega⟩

theorem late (h : Nat) (k : h%2=0) (g : 2≤h) : L h 0=2 := by
  have e := early (h-1) (by omega)
  apply best_eq (stairs.law _ _)
  refine ⟨.inr (.inl ⟨row (h-1),⟨g,rfl⟩,.inl e⟩),?_⟩
  rintro j (⟨_,p,_⟩ | ⟨y,f,u|⟨_,p,_⟩⟩ | ⟨y,f,_⟩)
  · omega
  · change 2≤h ∧ y=row (h-1) at f
    rw [f.2] at u
    rw [← u,show stairs.D (row (h-1)) 0=1 from e]; exact refl _
  · omega
  · change h%2=1 ∧ _ at f;omega

theorem first_rec (n : Nat) : L 1 (n+1)=better (L 1 n) (n+1)+1 := by
  apply stairs.recur
  refine ⟨.inr ⟨row 0,⟨rfl,rfl⟩,zero _⟩,?_⟩
  rintro _ (⟨y,m,rfl⟩|⟨y,m,rfl⟩)
  · change 2≤1 ∧ _ at m;omega
  · change 1%2=1 ∧ y=row 0 at m
    rw [m.2,show stairs.D (row 0) (n+1)=n+1 from zero _]; exact refl _

theorem even_rec (h n : Nat) (p : 2≤h) (e : h%2=0) :
    L h (n+1)=better (L h n) (better (L (h-1) n) (L (h-1) (n+1)))+1 := by
  apply stairs.recur
  refine ⟨.inl ⟨row (h-1),⟨p,rfl⟩,rfl⟩,?_⟩
  rintro _ (⟨y,m,rfl⟩|⟨y,m,rfl⟩)
  · change 2≤h ∧ y=row (h-1) at m
    rw [m.2]; exact refl _
  · change h%2=1 ∧ _ at m;omega

theorem odd_rec (h n : Nat) (p : 3≤h) (e : h%2=1) :
    L h (n+1)=better (L h n) (better (better (L (h-1) n) (L (h-1) (n+1))) (n+1))+1 := by
  let u := stairs.duo (row (h-1)) n
  apply stairs.recur
  constructor
  · rcases eq_or u (n+1) with f|f
    · exact .inl ⟨row (h-1),⟨by omega,rfl⟩,f.symm⟩
    · exact .inr ⟨row 0,⟨e,rfl⟩,(zero _).trans f.symm⟩
  · rintro _ (⟨y,m,rfl⟩|⟨y,m,rfl⟩)
    · change 2≤h ∧ y=row (h-1) at m
      rw [m.2]; exact (wins u _).1
    · change h%2=1 ∧ y=row 0 at m
      rw [m.2,show stairs.D (row 0) (n+1)=n+1 from zero _]; exact (wins u _).2

theorem roof_zero (h : Nat) : R h 0=L h 0+1 := by
  apply best_eq (stairs.law _ _)
  refine ⟨.inr (.inr ⟨row h,rfl,rfl⟩),?_⟩
  rintro _ (⟨_,p,_⟩ | ⟨y,f,_⟩ | ⟨y,f,rfl⟩)
  · omega
  · exact False.elim f
  · change y=row h at f;subst y; exact refl _

theorem roof_rec (h n : Nat) : R h (n+1)=better (R h n) (L h (n+1))+1 := by
  apply stairs.recur
  refine ⟨.inr ⟨row h,rfl,rfl⟩,?_⟩
  rintro _ (⟨y,m,rfl⟩|⟨y,m,rfl⟩)
  · exact False.elim m
  · change y=row h at m; subst y; exact refl _

end Pass.Stairs
