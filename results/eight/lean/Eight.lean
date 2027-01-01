import Std

/-!
An eight-phase exclusion rule with least additive period 480.
All finite checks in this file use kernel reduction. The infinite mex
condition is proved by constructing the inverse permutation.
-/
namespace Mex.Eight
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def jump (n : Nat) : Nat :=
  match n % 8 with
  | 0 => 11 | 1 => 14 | 2 => 12 | 3 => 10
  | 4 => 14 | 5 => 11 | 6 => 14 | _ => 10

/-- Forbidden deviations y−n. Retain negative deviations even at small n. -/
def banned (n : Nat) (d : Int) : Prop :=
  -2 ≤ d ∧ d ≤ 10 ∧ d+3 ≠ (jump n : Int)

def mexAt (G : Nat → Nat) (n : Nat) : Prop :=
  (∀ j < n, G j ≠ G n) ∧ ¬ banned n ((G n : Int) - n) ∧
    ∀ y < G n, banned n ((y : Int) - n) ∨ ∃ j < n, G j = y

def periodic (G : Nat → Nat) (a k : Nat) : Prop :=
  ∀ n ≥ a, G (n+k) = G n + k

def forced (p : Nat) : Prop :=
  ∀ n d, banned (n+p) d ↔ banned n d

def active (n : Nat) : Bool :=
  n%32 == 0 || n%32 == 11 || n%32 == 21 ||
  n%24 == 1 || n%24 == 15 ||
  n%40 == 2 || n%40 == 14 || n%40 == 28

def back (n : Nat) : Nat :=
  match n % 8 with
  | 0 => 11 | 1 => 10 | 2 => 14 | 3 => 11
  | 4 => 14 | 5 => 10 | 6 => 12 | _ => 14

def advance (n : Nat) := if active n then jump n else 0
def retreat (n : Nat) := if active n then back n else 0
def G (n : Nat) := n + advance n - 3
def address (t : Nat) := t - retreat t

private def scan (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => scan P i && P i

private theorem checked (P : Nat → Prop) [DecidablePred P] (n : Nat)
    (h : scan (fun j => decide (P j)) n) : ∀ j < n, P j := by
  induction n with
  | zero => intro j l; omega
  | succ k ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j l
    by_cases e : j = k
    · exact e.symm ▸ h.2
    exact ih h.1 j (by omega)

theorem forces_eight : forced 8 := by
  intro n d
  have e : jump (n+8) = jump n := by unfold jump;rw [show (n+8)%8=n%8 by omega]
  rw [banned,banned,e]

theorem forces_only {p : Nat} (h : forced p) : p%8 = 0 := by
  have b : ¬ banned (2+p) 9 := mt (h 2 9).mp (by unfold banned;decide)
  have e : jump (2+p) = 12 := by unfold banned at b;omega
  unfold jump at e
  split at e <;> omega

theorem extreme (n : Nat) (d : Int) (h : banned n d) : -2 ≤ d ∧ d ≤ 10 :=
  ⟨h.1,h.2.1⟩

theorem extremes : banned 1 (-2) ∧ banned 1 10 := by unfold banned;decide

theorem advance_mod (n : Nat) : advance (n%480) = advance n := by
  unfold advance active jump
  rw [show n%480%32=n%32 by omega, show n%480%40=n%40 by omega,
    show n%480%24=n%24 by omega, show n%480%8=n%8 by omega]

theorem retreat_mod (n : Nat) : retreat (n%480) = retreat n := by
  unfold retreat active back
  rw [show n%480%32=n%32 by omega, show n%480%40=n%40 by omega,
    show n%480%24=n%24 by omega, show n%480%8=n%8 by omega]

private def links (n : Nat) : Prop :=
  retreat (n+advance n) = advance n ∧ advance (n+480-retreat n) = retreat n ∧
  retreat n ≤ 14 ∧ (advance n = 0 ↔ retreat n = 0) ∧ advance n ≤ 14 ∧
  (advance n = 11 → advance (n+1) = 14 → advance (n+2) = 12 → n=0)

private instance (n : Nat) : Decidable (links n) := by unfold links;infer_instance

private theorem all_links : ∀ n < 480, links n := by
  apply checked
  decide +kernel

theorem bounds (n : Nat) :
    retreat n ≤ 14 ∧ (advance n = 0 ↔ retreat n = 0) ∧ advance n ≤ 14 := by
  have h := all_links (n%480) (by omega)
  unfold links at h
  rw [retreat_mod,advance_mod] at h
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem valid (n : Nat) : 3 ≤ n + advance n := by
  by_cases b : n < 3
  · exact checked (fun i => 3 ≤ i + advance i) 3 (by decide +kernel) n b
  omega

theorem safe (n : Nat) (l : 3 ≤ n) : retreat n ≤ n := by
  by_cases b : n < 14
  · exact checked (fun i => 3 ≤ i → retreat i ≤ i) 14 (by decide +kernel) n b l
  exact Nat.le_trans (bounds n).1 (by omega)

theorem left (n : Nat) : address (G n+3) = n := by
  have h := (all_links (n%480) (by omega)).1
  rw [advance_mod,← retreat_mod] at h
  have e : (n%480+advance n)%480 = (n+advance n)%480 := by omega
  rw [e,retreat_mod] at h
  rw [address,G,Nat.sub_add_cancel (valid n),h,Nat.add_sub_cancel]

theorem right (t : Nat) (l : 3 ≤ t) : G (address t) = t-3 := by
  have le := safe t l
  have b := (bounds t).1
  have h := (all_links (t%480) (by omega)).2.1
  rw [retreat_mod, ← advance_mod] at h
  rw [show (t%480+480-retreat t)%480=(t-retreat t)%480 by omega,advance_mod] at h
  unfold G address
  rw [h,Nat.sub_add_cancel le]

theorem mex (n : Nat) : mexAt G n := by
  refine ⟨?_,?_,?_⟩
  · intro j lt e
    have : j = n := by rw [← left j,e,left]
    omega
  · have a := valid n
    unfold banned G
    unfold advance at a ⊢
    split at a <;> simp_all only [if_true,if_false, Bool.false_eq_true] <;> omega
  · intro y lt
    have b := (bounds n).2.2
    have e := right (y+3) (by omega)
    rw [Nat.add_sub_cancel] at e
    by_cases l : address (y+3) < n
    · exact .inr ⟨_,l,e⟩
    have le : n ≤ y+3 := by unfold address at l;omega
    have ne : n ≠ y+3 := by
      intro eq
      have a : retreat n = 0 := by rw [← eq] at l;unfold address at l;omega
      have h := (bounds n).2.1.mpr a
      unfold G at lt
      omega
    left
    unfold G at lt
    unfold banned
    have le' : advance n ≤ jump n := by unfold advance; split <;> omega
    omega

theorem period : periodic G 0 480 := by
  intro n _
  have e : advance (n+480) = advance n := by
    rw [← advance_mod (n+480),show (n+480)%480=n%480 by omega,advance_mod]
  have := valid n
  unfold G
  omega

theorem least {a k : Nat} (h : periodic G a k) : k%480 = 0 := by
  have key : ∀ i < 3, advance (k+i) = advance i := by
    intro i _
    have e := h (480*a+i) (by omega)
    have s := valid (480*a+i)
    have t := valid (480*a+i+k)
    have u : advance (480*a+i+k) = advance (k+i) := by
      rw [← advance_mod (480*a+i+k),show (480*a+i+k)%480 = (k+i)%480 by omega,advance_mod]
    have v : advance (480*a+i) = advance i := by
      rw [← advance_mod (480*a+i),show (480*a+i)%480=i%480 by omega,advance_mod]
    unfold G at e
    omega
  have eq : ∀ i < 3, advance (k%480+i) = advance i := by
    intro i l
    rw [← advance_mod (k%480+i),show (k%480+i)%480=(k+i)%480 by omega,advance_mod]
    exact key _ l
  exact (all_links (k%480) (by omega)).2.2.2.2.2 (eq 0 (by decide))
    (eq 1 (by decide)) (eq 2 (by decide))

/-- The constraint counts at most three positive parts. Zero is padding
and contributes one to the lcm. -/
def score (x y z : Nat) := Nat.lcm (Nat.lcm (max 1 x) (max 1 y)) (max 1 z)

theorem printed : (∀ x y z, x+y+z=13 → score x y z ≤ 42) ∧ score 6 7 0 = 42 := by
  refine ⟨?_,by decide +kernel⟩
  have table : ∀ x < 14, ∀ y < 14, x+y ≤ 13 → score x y (13-x-y) ≤ 42 := by
    have aux : ∀ x < 14, scan (fun y => decide (x+y ≤ 13 → score x y (13-x-y) ≤ 42)) 14 = true := by
      apply checked
      decide +kernel
    exact fun x hx => checked (fun y => x+y ≤ 13 → score x y (13-x-y) ≤ 42) _ (aux x hx)
  intro x y z e
  rw [show z = 13-x-y by omega]
  exact table x (by omega) y (by omega) (by omega)

theorem three_parts : ∀ x y z, x+y+z ≤ 13 → score x y z ≤ 60 := by
  let ok := fun x y z => decide (x+y+z ≤ 13 → score x y z ≤ 60)
  have table : scan (fun x => scan (fun y => scan (ok x y) 14) 14) 14 = true := by
    unfold ok
    decide +kernel
  have un (P : Nat → Bool) (h : scan P 14) : ∀ j < 14, P j = true := by
    apply checked
    simpa using h
  intro x y z b
  have h := un (ok x y) (un (fun v => scan (ok x v) 14)
    (un _ table x (by omega)) y (by omega)) z (by omega)
  exact of_decide_eq_true h b

theorem failure {a k : Nat} (positive : 0 < k) (h : periodic G a k) :
    42*8 < k ∧ 42*8+7+1 < a+k := by
  have := least h
  omega

theorem seed : G 0 = 8 := by decide +kernel

end Mex.Eight
