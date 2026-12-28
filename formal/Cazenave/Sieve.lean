import Std

/-! Kernel-evaluable certificates on small labelled graphs.
The last vertex has its k neighbours first. The other edges use triangular
bit indices. No graph theory or spectral arithmetic enters the finite loop. -/
namespace RandicGap.Removal.Sieve

def sums (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sums f n + f n

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

def someAt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => f n || someAt f n

def tri (n : Nat) := n*(n-1)/2
def adj (n k g i j : Nat) :=
  let a := max i j
  let b := min i j
  i != j && if a=n-1 then decide (b<k) else decide (g / 2^(tri a+b) % 2 = 1)

def degree (n k g i : Nat) := sums (fun j => (adj n k g i j).toNat) n

/-- Digit j in base 1024 is floor(1000 / sqrt j), with digit zero set to zero.
Only the lower-bound direction is used, proved separately by integer squaring. -/
def val (j : Nat) :=
  (362211074917901302918058625728664686375562913346169925755235110202254292918272/1024^j)%1024

def low (n k g : Nat) :=
  sums (fun i => sums (fun j => if adj n k g i j then val (degree n k g i*degree n k g j) else 0) n) n

def better (n k g : Nat) (m : Nat → Bool) (w : Nat → Nat) :=
  every (fun i =>
    let v := sums (fun j => if i != j && (adj n k g i j != (m i && m j)) then w j else 0) n
    0 < w i && decide (4000000*(v+(n-1)*w i) < (low n k g ^ 2 + 4000000 * (m i).toNat)* w i)) n

def valid (n k g : Nat) :=
  every (fun i => decide (0 < degree n k g i)) n &&
  someAt (fun i => decide (2 ≤ degree n k g i)) (n-1)

/-- Try four choices of a marked set and positive row weights. -/
def verify (n k g : Nat) : Bool :=
  let a := fun i => decide (2 ≤ degree n k g i)
  !valid n k g || better n k g a (fun _ => 1) ||
  better n k g (fun _ => true) (fun i => n-degree n k g i) ||
  better n k g a (fun i => if a i then 5 else 8) ||
  someAt (fun v => better n k g (fun i => a i || i == v)
    (fun i => if n==5 then (if a i then 2 else 3) else 1)) n

theorem every_spec {f : Nat → Bool} {n : Nat} :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true,ih]
    exact ⟨fun ⟨hn,h⟩ i hi ↦ if e : i=n then e.symm ▸ hn else h i (by omega),
           fun h ↦ ⟨h n (by omega),fun i hi ↦ h i (by omega)⟩⟩

theorem someAt_spec {f : Nat → Bool} {n : Nat} :
    someAt f n = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [someAt]
  | succ n ih =>
    rw [someAt,Bool.or_eq_true,ih]
    constructor
    · rintro (hn | ⟨i,hi,h⟩)
      · exact ⟨n,by omega,hn⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i=n
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨i,by omega,h⟩

theorem val_sq {j : Nat} (h : j ≤ 25) : j * val j ^ 2 ≤ 1000000 := by
  have he : every (fun i ↦ decide (i * val i ^ 2 ≤ 1000000)) 26 = true := by decide +kernel
  exact of_decide_eq_true (every_spec.mp he j (by omega))

theorem exists_mark {n k g : Nat} (h : valid n k g = true) (hv : verify n k g = true) :
    ∃ m w, better n k g m w = true := by
  simp only [verify,h,Bool.not_true,Bool.false_or,Bool.or_eq_true,someAt_spec] at hv
  rcases hv with ((h1 | h2) | h3) | ⟨v,_,h4⟩
  · exact ⟨_,_,h1⟩
  · exact ⟨_,_,h2⟩
  · exact ⟨_,_,h3⟩
  · exact ⟨_,_,h4⟩

end RandicGap.Removal.Sieve
