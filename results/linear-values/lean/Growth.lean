import Orient
import Brackets

/-! An explicit family of bounds with adjustable cutoff. No asymptotic assumptions. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

theorem copies_any (r m : Nat) (hr : 0<r) :
    (1+m)^r≤2^(r*r+m) := by
  have b : 1+m≤r*(1+m/r) := by
    have a := Nat.div_add_mod m r
    have c := Nat.mod_lt m hr
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have y : 1+m≤2^(r+m/r) := by
    rw [Nat.pow_add]
    apply Nat.le_trans b
    have l : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
    exact Nat.mul_le_mul l (by rw [Nat.add_comm]; exact Nat.lt_two_pow_self)
  have z := Nat.pow_le_pow_left y r
  rw [←Nat.pow_mul,Nat.add_mul] at z
  exact Nat.le_trans z (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _))

def schedule (n : Nat) : Policy where
  mult := n+2
  names := prune (forms n)
  clean := prune_ok _
  complete z h := (prune_mem _ _).mpr ((forms_all _ _).mpr (by omega))
  fee _ := (n+2)*(n+2)
  rule z _ m := by
    apply Nat.le_trans (copies_any (n+2) m (by omega))
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul z.count 1 m,Nat.one_mul]; omega

theorem fee_bound (n : Nat) :
    total (schedule n).names (schedule n).fee≤(n+2)*(n+2)*4^(n+1) := by
  change total (prune (forms n)) (fun _ => (n+2)*(n+2))≤_
  rw [t_const]
  apply Nat.mul_le_mul_left
  apply many_shapes (prune_ok _)
  intro x h
  exact Nat.lt_succ_of_le ((forms_all _ _).mp ((prune_mem _ _).mp h))

variable {V : Type} [Covered V] {G : Graph V}

theorem average (F : Roots V) (A : SetOf V) (l : Nat) (D : Policy) :
    D.mult*mass A (fun x => level (startsAt F.edges x) l) + size A ≤
    (2*D.mult+total D.names D.fee)*size A+order V := by
  have u : mass A (fun x => D.mult*level (startsAt F.edges x) l)≤
      mass A (fun x => D.mult+total D.names D.fee+D.mult*F.along A x+F.bill A x) :=
    mass_le (fun x _ => upper_level (F.rate_for A x D) l)
  rw [mass_times,mass_add,mass_add,mass_times,mass_const,Nat.add_mul] at u
  have := Nat.mul_le_mul_left D.mult (F.links A)
  have := F.paid A
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem policy_bound (a : Forest G) (l : Nat) (h : 2^l≤G.value) (D : Policy) :
    D.mult*l*G.value+2*D.mult+G.value ≤
    (4*D.mult+total D.names D.fee)*G.value+order V := by
  obtain ⟨F,rfl⟩ := a
  obtain ⟨A,s⟩ := representatives F.edges
  have t := Nat.mul_le_mul_left D.mult (threshold_sum s l)
  rw [s.1,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm D.mult 2,
    Nat.mul_left_comm D.mult 2] at t
  have m := average F A l D
  rw [s.1,Nat.add_mul,Nat.mul_assoc] at m
  have := Nat.mul_le_mul_left D.mult h
  rw [Nat.add_mul,Nat.mul_assoc 4]
  omega

/-- Take r about log-base-4 of l, where l is a binary logarithm of the target. -/
theorem growth (s : Simple G) (a : LeafTest G) (l r : Nat) (h : 2^l≤G.value) (hr : 2≤r) :
    r*l*G.value+2*r+G.value≤(4*r+r*r*4^(r-1))*G.value+order V := by
  let n := r-2
  have p : (schedule n).mult=r := by change n+2=r; unfold n; omega
  have t := policy_bound (to_forest s a) l h (schedule n)
  rw [p] at t
  apply Nat.le_trans t
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  have v := fee_bound n
  rwa [show n+2=r by unfold n; omega,show n+1=r-1 by unfold n; omega] at v

theorem spare (r : Nat) (a : 2≤r) : 4*r+r*r*4^(r-1)≤4^(2*r) := by
  have q : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have sq : r*r≤4^r := by
    have h := Nat.mul_le_mul q q
    rw [←Nat.pow_add,←Nat.two_mul,Nat.pow_mul] at h
    exact h
  have b : r*r*4^(r-1)≤4^(2*r-1) := by
    have h := Nat.mul_le_mul_right (4^(r-1)) sq
    rwa [←Nat.pow_add,show r+(r-1)=2*r-1 by omega] at h
  have c : 4*r≤4^(2*r-1) := by
    have h : r≤4^(2*r-2) := Nat.le_trans q
      (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤4) _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have g := Nat.mul_le_mul_right 4 h
    rw [←Nat.pow_succ,show (2*r-2).succ=2*r-1 by omega,Nat.mul_comm r 4] at g
    exact g
  have e : 4^(2*r)=4^(2*r-1)*4 := by rw [←Nat.pow_succ,show (2*r-1).succ=2*r by omega]
  omega

theorem logarithms (s : Simple G) (a : LeafTest G) (l r : Nat)
    (h : 2^l≤G.value) (hr : 2≤r) (u : 4^(2*r)≤l) :
    (r-1)*l*G.value≤order V := by
  have q := growth s a l r h hr
  have b := Nat.mul_le_mul_right G.value (Nat.le_trans (spare r hr) u)
  have e : (r-1)*l*G.value+l*G.value=r*l*G.value := by
    rw [←Nat.add_mul,←Nat.succ_mul,show (r-1).succ=r by omega]
  omega

end
end StoneValues.Linear.Wood
