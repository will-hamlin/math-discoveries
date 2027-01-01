import Tally

namespace Caps
set_option maxHeartbeats 1300000

def support (x : Board) := O x+E x
def B (k : Nat) (x : Board) := O x=k+1 ∧ E x=0
def C (k : Nat) (x : Board) := k<O x ∧ F x=2*k+2 ∧ U x=0
def Cold (k : Nat) (x : Board) := O x=0 ∨ B k x ∨ C k x

def Score (k : Nat) (x : Board) (r : Nat) :=
  (O x=0 ∧
    ((E x≤k ∧ r=x.sum) ∨
     (E x=k+1 ∧ r+2*k=x.sum+2) ∨
     (k+2≤E x ∧ r+2=x.sum))) ∨
  (B k x ∧ r+k=x.sum+1) ∨
  (C k x ∧ ((E x=0 ∧ r+O x=x.sum+4) ∨ (0<E x ∧ r+O x=x.sum+2)))

theorem desc {k : Nat} {x y : Board} (g : move k x y) :
    ∃ a b c d,Can x a b c d ∧ Net x y a b c d ∧
      1≤a+b+c+d ∧ a+b+c+d≤k ∧ y.sum+(a+b+c+d)=x.sum := by
  obtain ⟨t,h,l,r⟩ := g
  obtain ⟨a,b,c,d,p,f,u⟩ := h.summary
  subst t
  exact ⟨a,b,c,d,p,u,l,r,h.sum.1⟩

theorem independent {k : Nat} (hk : 2≤k) {x y : Board}
    (g : move k x y) (p : Cold k x) : ¬Cold k y := by
  obtain ⟨a,b,c,d,h,q,l,r,_⟩ := desc g
  intro f
  simp only [Can,Net,Cold,B,C,F] at h q p f
  rcases p with p|p|p <;> rcases f with f|f|f <;> omega

theorem to_even {k : Nat} (x : Board) (p : 0<O x) (q : O x≤k) :
    ∃ y,move k x y ∧ O y=0 ∧ E y=E x+U x ∧ y.sum+O x=x.sum := by
  have v := caps x
  obtain ⟨y,g,h,f⟩ := build (k:=k) x (O x-U x) 0 (U x) 0
    (by unfold Can;omega) (by omega) (by omega)
  unfold Net at h
  exact ⟨y,g,by omega,by omega,by omega⟩

theorem to_B {k : Nat} (x : Board)
    (h : k+1≤support x) (q : E x+U x≤k+1)
    (low : k+1<F x) (up : F x≤2*k+1) :
    ∃ y,move k x y ∧ B k y ∧ y.sum+F x=x.sum+k+1 := by
  have t := caps x
  simp only [F,support] at low up h
  obtain ⟨y,g,m,f⟩ := build (k:=k) x (O x+E x-(k+1)) (E x-V x) 0 (V x)
    (by unfold Can;omega) (by omega) (by omega)
  unfold Net at m
  refine ⟨y,g,?_,?_⟩
  · unfold B;omega
  · unfold F;omega

theorem to_C {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x)
    (p : k<O x) (q : 2*k+2≤F x) (out : ¬C k x) :
    ∃ y,move k x y ∧ C k y := by
  have v := caps x
  let j := F x+U x-(2*k+2)
  let b := min j (E x-V x)
  have u : 1≤j ∧ U x≤j ∧ j+U x+V x≤k ∧ 2*(U x+V x)≤k+1 := by
    have g := fourth x
    unfold j
    simp only [Zone,H,W,C] at h out
    omega
  obtain ⟨y,g,r,_⟩ := build (k:=k) x (j-b) b (U x) 0
    (by unfold Can b;omega) (by omega) (by omega)
  refine ⟨y,g,?_⟩
  unfold C
  unfold Net at r
  unfold b j at *
  unfold F at *
  omega

theorem response {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x)
    (w : ¬Cold k x) : ∃ y,move k x y ∧ Cold k y := by
  by_cases l : O x≤k
  · obtain ⟨y,g,t,_⟩ := to_even x (by unfold Cold at w;omega) l
    exact ⟨y,g,.inl t⟩
  by_cases u : 2*k+2≤F x
  · obtain ⟨y,g,t⟩ := to_C hk x h (by omega) u (fun a => w (.inr (.inr a)))
    exact ⟨y,g,.inr (.inr t)⟩
  have p : ¬B k x := fun a => w (.inr (.inl a))
  simp only [Zone,H,W,F,B] at h p u
  obtain ⟨y,g,t,_⟩ := to_B (k:=k) x (by unfold support;omega) (by omega)
    (by unfold F;omega) (by unfold F;omega)
  exact ⟨y,g,.inr (.inl t)⟩

theorem cold_iff {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) :
    Cold k x ↔ L k x%2=0 := by
  induction e : x.sum using Nat.strongRecOn generalizing x with
  | ind s ih =>
    constructor
    · intro p
      by_cases a : L k x%2=0
      · exact a
      obtain ⟨_,⟨y,g,rfl⟩,f⟩ := (law k x).next (by omega)
      have t := down k x y g
      exact False.elim (independent hk g p
        ((ih y.sum (by omega) y (zone_child h g) rfl).mpr (by omega)))
    · intro p
      by_cases a : Cold k x
      · exact a
      obtain ⟨y,g,f⟩ := response hk x h a
      have t := down k x y g
      have := (ih y.sum (by omega) y (zone_child h g) rfl).mp f
      have := (law k x).delay p _ ⟨y,g,rfl⟩
      omega

end Caps
