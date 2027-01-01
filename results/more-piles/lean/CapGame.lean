import Height

/-! Slow Moore Nim. The list contains ordinary pile sizes, including zeros.
Take x y t decrements exactly t distinct positive entries of x by one. -/
namespace Caps
open Pass Seven.Clock
set_option maxHeartbeats 1200000

abbrev Board := List Nat

inductive Take : Board → Board → Nat → Prop
  | nil : Take [] [] 0
  | skip {x y t} (n : Nat) : Take x y t → Take (n::x) (n::y) t
  | hit {x y t} (n : Nat) : Take x y t → Take ((n+1)::x) (n::y) (t+1)

def high : Board → Nat
  | [] => 0
  | n::x => max n (high x)

theorem Take.sum {x y t} (q : Take x y t) :
    y.sum+t=x.sum ∧ high y≤high x := by
  induction q <;> simp only [List.sum_cons,List.sum_nil,high] <;> omega

theorem Take.zero {x y} (q : Take x y 0) : x=y := by
  induction x generalizing y with
  | nil => cases q; rfl
  | cons i x ih =>
    cases q with
    | skip _ v => rw [ih v]

theorem idle (x : Board) : Take x x 0 := by
  induction x with
  | nil => exact .nil
  | cons i _ h => exact .skip i h

def move (k : Nat) (x y : Board) := ∃ t,Take x y t ∧ 1≤t ∧ t≤k

theorem down (k : Nat) (x y : Board) (a : move k x y) : y.sum<x.sum := by
  obtain ⟨t,h,b,_⟩ := a; have := h.sum; omega

noncomputable def L (k : Nat) (x : Board) := value (move k) List.sum (down k) x

theorem law (k : Nat) (x : Board) : Rule (fun j => ∃ y,move k x y ∧ L k y=j) (L k x) :=
  rule (move k) List.sum (down k) x

def game (k : Nat) : Arena Board where
  joint x y := ∃ t,Take x y t ∧ 1≤t ∧ t<k
  alone x y := 0<k ∧ Take x y k
  rank := List.sum
  down := by
    intro x y g
    rcases g with ⟨t,h,b,_⟩|⟨b,h⟩ <;> have := h.sum <;> omega

theorem equal (k : Nat) (hk : 1≤k) (x : Board) (n : Nat) :
    L k (n::x)=(game k).D x n := by
  induction eq : x.sum+n using Nat.strongRecOn generalizing x n with
  | ind s ih =>
    have e : (fun j => ∃ y,move k (n::x) y ∧ L k y=j)=(game k).opt x n := by
      funext j; apply propext
      constructor
      · rintro ⟨y,⟨t,h,r,u⟩,rfl⟩
        cases h with
        | @skip _ w _ _ g =>
          have := g.sum
          have q := (ih (w.sum+n) (by omega) w n rfl).symm
          by_cases c : t=k
          · subst t;exact .inr (.inr ⟨w,⟨hk,g⟩,q⟩)
          · exact .inr (.inl ⟨w,⟨t,g,r,by omega⟩,.inl q⟩)
        | @hit _ w a i g =>
          have := g.sum
          have q := (ih (w.sum+i) (by omega) w i rfl).symm
          by_cases c : a=0
          · subst a; rw [← g.zero] at q ⊢;exact .inl ⟨i,rfl,q⟩
          · exact .inr (.inl ⟨w,⟨a,g,by omega,by omega⟩,.inr ⟨i,rfl,q⟩⟩)
      · rintro (⟨m,rfl,rfl⟩|⟨y,⟨t,g,r,u⟩,rfl|⟨m,rfl,rfl⟩⟩|⟨y,⟨_,g⟩,rfl⟩)
        · exact ⟨_,⟨1,.hit m (idle x),by decide,hk⟩,ih (x.sum+m) (by omega) x m rfl⟩
        · have := g.sum
          exact ⟨_,⟨t,.skip n g,r,by omega⟩,ih (y.sum+n) (by omega) y n rfl⟩
        · have := g.sum
          exact ⟨_,⟨t+1,.hit m g,by omega,by omega⟩,ih (y.sum+m) (by omega) y m rfl⟩
        · have := g.sum
          exact ⟨_,⟨k,.skip n g,hk,Nat.le_refl _⟩,ih (y.sum+n) (by omega) y n rfl⟩
    have h := law k (n::x)
    rw [e] at h
    exact rule_eq h ((game k).law x n)

def Period (k : Nat) : Prop :=
  ∀ x : Board,∀ n : Nat, high x≤n → x.sum+1≤n+2*k → L k ((n+2)::x)=L k (n::x)+2

def Witness (k : Nat) : Prop :=
  let x := List.replicate (2*k+1) 1
  L k (1::x)=4 ∧ L k (3::x)=5

end Caps
