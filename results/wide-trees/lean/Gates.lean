import Cut
import Forks

/-! One forbidden interval per gate. Arbitrary endings agree below the entire cutoff. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

variable {i r : Nat}

/-- For r extra ordinary arms, unfold the same budget updates as in the forest. -/
def limit : Nat → Nat → Nat
  | h,0 => h
  | h,r+1 => limit (h+(2*h+1)) r

def fan : Nat → Nat → Wood → Wood
  | h,0,t => path (2*h+2) t
  | h,r+1,t => arm (2*h+1) ⋄ fan (h+(2*h+1)) r t

def blockSize (r : Nat) := 2^(r+1)

theorem odd_mass (h : Nat) : mass (arm (2*h+1))=2*h+1 := by
  simp [arm,path_mass,mass]

theorem widen (r h : Nat) (t x : Wood) (s : mass x≤h) :
    g (x ⋄ fan h r t)/blockSize r=g x := by
  induction r generalizing h x with
  | zero =>
    change g (x ⋄ path (2*h+2) t)/2=g x
    exact halve x t _ (by omega)
  | succ r ih =>
    have w : mass (x ⋄ arm (2*h+1))≤h+(2*h+1) := by
      change mass x + mass (arm (2*h+1))≤_
      rw [odd_mass]; omega
    have p : blockSize (r+1)=blockSize r*2 := Nat.pow_succ _ _
    rw [fan,assoc,p,←Nat.div_div_eq_div_mul,ih _ _ w]
    exact halve x empty _ (by omega)

theorem fan_same (a : Same (limit h r) k y z) :
    Same h k (fan h r y) (fan h r z) := by
  induction r generalizing h with
  | zero => exact before _ a
  | succ r ih =>
    rw [fan,fan]; apply beside
    rw [odd_mass]
    exact ih a

def help (h i : Nat) :=
  if i=0 ∨ i=3 then bud (pairFork h) else bud (bud (pairFork h))

theorem skip (s : mass x≤h) (p : i<4) : g (x ⋄ help h i)≠i := by
  have a := layer2 (cascade h)
  have b := layer3 a
  unfold help
  split
  · have := a x s; omega
  · have := b x s; omega

def budget (h i r : Nat) := 3*limit (h+mass (help h i)) r+3

def gate (h i r : Nat) (t : Wood) :=
  help h i ⋄ fan (h+mass (help h i)) r t

theorem forbidden (t : Wood) (s : mass x≤h) (p : i<4) :
    g (x ⋄ gate h i r t)<i*blockSize r ∨ (i+1)*blockSize r≤g (x ⋄ gate h i r t) := by
  unfold gate
  rw [assoc]
  have d := widen r (h+mass (help h i)) t (x ⋄ help h i) (Nat.add_le_add_right s _)
  have w := skip s p
  have z : 0<blockSize r := Nat.pow_pos (by decide)
  rcases Nat.lt_or_gt_of_ne w with l | l
  · exact .inl ((Nat.div_lt_iff_lt_mul z).mp (by omega))
  · apply Or.inr
    apply (Nat.le_div_iff_mul_le z).mp
    omega

def shield (r : Nat) : Nat → Nat → Wood → Wood
  | _,0,t => t
  | h,i+1,t => bud (gate h i r (shield r (budget h i r) i t))

theorem protected_scores (r h i : Nat) (p : i≤4) (a b : Wood) :
    Same h (i*blockSize r) (shield r h i a) (shield r h i b) := by
  induction i generalizing h with
  | zero =>
    simp only [Nat.zero_mul]
    intro x s j e; omega
  | succ i ih =>
    rw [shield,shield]
    apply advance
    apply apart (k:=i*blockSize r)
    · unfold gate
      apply beside
      apply fan_same
      intro x t
      exact ih (budget h i r) (by omega) x (by unfold budget; omega)
    · intro x s
      exact ⟨forbidden _ s (by omega),forbidden _ s (by omega)⟩

end
end StoneValues.Thin.Wide
