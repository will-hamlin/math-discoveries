import Std
namespace Heights
set_option maxHeartbeats 2200000

/-! A board has one nonnegative integer coordinate per resource.
The index type just needs a distinguished element. In the finite
case take Fin (n+1). The scale w gives one bundle of resources. -/
abbrev Board (ι : Type) := ι → Nat

structure Scale (ι : Type) where
  w : Board ι
  pos : ∀ i, 0<w i
  first : ι

variable {ι : Type} (s : Scale ι)

def Fits (x : Board ι) (n : Nat) := ∀ i,n*s.w i≤x i
def Rank (x : Board ι) (n : Nat) := Fits s x n ∧ ∃ i,x i<(n+1)*s.w i

theorem exists_rank (x : Board ι) : ∃ n, Rank s x n := by
  have search (m : Nat) (b : ¬Fits s x m) : ∃ n,Rank s x n := by
    induction m with
    | zero => exact False.elim (b (by intro i; simp))
    | succ m ih =>
      by_cases t : Fits s x m
      · refine ⟨m,t,?_⟩
        apply Classical.byContradiction;intro f
        apply b;intro i
        apply Nat.le_of_not_lt;intro g
        exact f ⟨i,g⟩
      · exact ih t
  apply search (x s.first+1)
  intro g
  have h := g s.first
  have := Nat.mul_le_mul_left (x s.first+1) (s.pos s.first)
  omega

noncomputable def H (x : Board ι) := Classical.choose (exists_rank s x)

theorem rank (x : Board ι) : Rank s x (H s x) :=
  Classical.choose_spec (exists_rank s x)

theorem compare {x y : Board ι} {m n : Nat} (l : Fits s x m) (r : Rank s y n)
    (u : ∀ i,x i≤y i) : m≤n := by
  obtain ⟨i,j⟩ := r.2
  have w := l i
  have p := u i
  by_cases b : m≤n
  · exact b
  have := Nat.mul_le_mul_right (s.w i) (show n+1≤m by omega)
  omega

theorem height_eq {x : Board ι} {n : Nat} (g : Rank s x n) : H s x=n :=
  Nat.le_antisymm (compare s (rank s x).1 g (fun _ => Nat.le_refl _))
    (compare s g.1 (rank s x) (fun _ => Nat.le_refl _))

def add (x : Board ι) (n : Nat) : Board ι := fun i => x i+n*s.w i
def peel (x : Board ι) (n : Nat) : Board ι := fun i => x i-n*s.w i

theorem raised (x : Board ι) (n : Nat) : H s (add s x n)=H s x+n := by
  obtain ⟨a,i,b⟩ := rank s x
  apply height_eq
  constructor
  · intro k;have := a k;rw [Nat.add_mul];unfold add;omega
  · refine ⟨i,?_⟩
    rw [show H s x+n+1=H s x+1+n by omega,Nat.add_mul]
    unfold add;omega

theorem restored (x : Board ι) {n : Nat} (l : n≤H s x) : add s (peel s x n) n=x := by
  funext i
  have m := Nat.mul_le_mul_right (s.w i) l
  have := (rank s x).1 i
  simp only [add,peel];omega

theorem lowered (x : Board ι) {n : Nat} (l : n≤H s x) :
    H s (peel s x n)+n=H s x := by rw [← raised,restored s x l]

structure Rules (s : Scale ι) (C : Nat) where
  allowed : Board ι → Prop
  bounded : ∀ u,allowed u → ∀ i,u i≤C*s.w i
  nonzero : ∀ u,allowed u → ∃ i,0<u i

variable {C : Nat} (S : Rules s C)

def Move (x y : Board ι) := ∃ u,S.allowed u ∧ ∀ i,x i=y i+u i

theorem shifted {x y : Board ι} (m : Move s S x y) (n : Nat) :
    Move s S (add s x n) (add s y n) := by
  obtain ⟨u,b,g⟩ := m
  refine ⟨u,b,?_⟩
  intro i;unfold add;rw [g i];omega

theorem monotone {x y : Board ι} (m : Move s S x y) : H s y≤H s x := by
  obtain ⟨u,_,g⟩ := m
  apply compare s (rank s y).1 (rank s x)
  intro i;rw [g i];omega

/-- A predicate satisfying the normal-play recursion. -/
def Outcome (P : Board ι → Prop) :=
  ∀ x,P x ↔ ∀ y,Move s S x y → ¬P y

def Grundy (f : Board ι → Nat) :=
  (∀ x y, Move s S x y → f x≠f y) ∧
    ∀ x j,j<f x → ∃ y,Move s S x y ∧ f y=j

end Heights
