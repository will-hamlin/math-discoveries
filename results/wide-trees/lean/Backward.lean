import Sites

/-! Scores at all the extra branching points when the first mark is there. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

variable {r i : Nat}

/-- Looking back, retain the old inlet and all the arms except the onward one. -/
def pile : Nat → Nat → Wood → Wood
  | _,0,x => x
  | h,r+1,x => pile (h+(2*h+1)) r (x ⋄ arm (2*h+1))

theorem pile_size (r : Nat) (p : mass x≤h) : mass (pile h r x)≤limit h r := by
  induction r generalizing h x with
  | zero => exact p
  | succ r ih =>
    rw [pile,limit]
    apply ih
    change mass x + mass (arm (2*h+1))≤_
    rw [odd_mass]; omega

theorem pile_positive (r h : Nat) (x : Wood) (p : g x≠0 ∨ 0<r) :
    g (pile h r x)≠0 := by
  induction r generalizing h x with
  | zero => exact p.resolve_right (by omega)
  | succ r ih =>
    rw [pile]
    apply ih
    left
    intro e
    have a := ((zero _ _).mp e).2
    rw [path_zero] at a
    omega

theorem odd_path (p : g x≠0) (n : Nat) : g (path (2*n+3) x)=0 := by
  induction n with
  | zero =>
    change g (bud (bud (bud x)))=0
    rw [bud_zero]
    intro a
    exact bud_zero.mp a (bud_zero.mpr p)
  | succ n ih =>
    rw [show 2*(n+1)+3=2*n+3+1+1 by omega,path,path,bud_zero]
    intro a
    exact bud_zero.mp a ih

def priorGate (h i r : Nat) (x : Wood) :=
  let b := h+mass (help h i)
  path (2*limit b r+3) (pile b r (x ⋄ help h i))

theorem incoming (s : mass x≤h) (a : 0<r) (i : Nat) :
    mass (priorGate h i r x)≤budget h i r ∧ g (priorGate h i r x)=0 := by
  have v := pile_size r (x:=x ⋄ help h i) (h:=h+mass (help h i)) (Nat.add_le_add_right s _)
  unfold priorGate budget
  constructor
  · dsimp only
    rw [path_mass]; omega
  · exact odd_path (pile_positive _ _ _ (.inr a)) _

theorem low_gate (s : mass x≤h) (e : g x=0) (i r : Nat) (t : Wood) :
    g (x ⋄ gate h i r t)<2*blockSize r := by
  unfold gate
  rw [assoc]
  apply (Nat.div_lt_iff_lt_mul (show 0<blockSize r from Nat.pow_pos (by decide))).mp
  rw [widen _ _ _ _ (show mass (x ⋄ help h i)≤h+mass (help h i) from Nat.add_le_add_right s _)]
  have a := layer2 (cascade h)
  have b := layer3 a
  unfold help
  split
  · rw [(a x s).1 e]; decide
  · rw [(b x s).1 e]; decide

/-- The score when starting on each successive gate, with its full inward branch. -/
def gateScores (r : Nat) (t : Wood) : Nat → Nat → Wood → List Nat
  | _,0,_ => []
  | h,i+1,x =>
    g (x ⋄ gate h i r (shield r (budget h i r) i t)) ::
    gateScores r t (budget h i r) i (priorGate h i r x)

theorem later (s : mass x≤h) (e : g x=0) (a : 0<r) (u : 2*blockSize r≤k)
    (i : Nat) (t : Wood) : k ∉ gateScores r t h i x := by
  induction i generalizing h x with
  | zero => simp [gateScores]
  | succ i ih =>
    rw [gateScores,List.mem_cons]
    have v := incoming s a i
    have b := low_gate s e i r (shield r (budget h i r) i t)
    exact fun q => q.elim (fun w => by omega) (ih v.1 v.2)

theorem all_gates (p : Site r (i+1) n x h) (a : 0<r) (l : 2≤i) (b : i<4)
    (u : i*blockSize r≤k) (v : k<(i+1)*blockSize r) (t : Wood) :
    k ∉ gateScores r t (allowance x) (i+1) (path h (bud x)) := by
  have w := p.2.2.2.1
  have s : mass (path h (bud x))≤allowance x := by
    rw [path_mass,mass]; unfold allowance; omega
  rw [gateScores,List.mem_cons]
  have q := incoming s a i
  have d := forbidden (r:=r) (shield r (budget (allowance x) i r) i t) s b
  have e := Nat.le_trans (Nat.mul_le_mul_right _ l) u
  exact fun j => j.elim (fun f => by omega) (later q.1 q.2 a e i t)

end
end StoneValues.Thin.Wide
