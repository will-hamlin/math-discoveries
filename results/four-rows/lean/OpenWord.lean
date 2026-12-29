import Detector

/-! We count rows and columns from zero in Game. For readability the
table uses the one-based column c. Only remainders modulo five matter. -/
namespace Strip.Scan

def rule (n c r : Nat) : Bool :=
  let edge := r == 0 || r == 3
  match n with
  | 0 => if edge then c == 2 || c == 4 else c == 3
  | 1 => c == 3 || c == 4
  | 2 => c == 4
  | 3 => edge && c == 2
  | 4 => c != 0
  | _ => false

def AllOpenings : Prop := ∀ n x r : Nat, x < n → r < 4 →
  (¬Wins (opening n x r) ↔ rule (n%5) ((x+1)%5) r = true)

def blanks (n : Nat) := List.replicate n (0 : Nat)
def single (x r y : Nat) := blanks x ++ 2^r :: blanks y

@[simp] theorem blanks_succ (n : Nat) : blanks (n+1) = 0 :: blanks n :=
  List.replicate_succ

theorem single_along (x r y : Nat) (h : r < 4) : Along 16 (single x r y) := by
  have trailing {p : Nat} (a : p ≠ 16) (k : Nat) : Along p (blanks k) := by
    induction k generalizing p with
    | zero => exact a
    | succ k ih =>
      rw [blanks_succ,Along,phase,if_neg (fun e => a e.1)]
      exact ⟨by decide,Or.inr (Or.inl rfl),ih (by decide)⟩
  have u : 2^r < 16 := by
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  induction x with
  | zero =>
    change Along 16 (2^r::blanks y)
    rw [Along,phase,if_neg (fun e => (Nat.ne_of_gt (Nat.two_pow_pos r)) e.2)]
    exact ⟨u,Or.inl rfl,trailing (by omega) _⟩
  | succ x ih => exact ⟨by decide,Or.inl rfl,ih⟩

theorem pack_blank (n : Nat) : pack (blanks n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,ih]

theorem single_pos (x r y : Nat) : position (single x r y) = opening (x+1+y) x r := by
  have u : pack (single x r y) = site x r := by
    induction x with
    | zero =>
      change pack (2^r::blanks y) = _
      simp [pack,pack_blank,site]
    | succ x ih =>
      change pack (0::single x r y) = _
      rw [pack,ih,Nat.zero_or,site,site,Nat.shiftLeft_eq,← Nat.pow_add,
        show 5*x+r+5 = 5*(x+1)+r by omega]
  have n : (single x r y).length = x+1+y := by simp [single,blanks]; omega
  rw [position,n,u,after_first]

def drift (a : Machine) (i n : Nat) := a.read i (blanks n)

theorem drift_add (a : Machine) (i m n : Nat) :
    drift a i (m+n) = drift a (drift a i m) n := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change drift a (a.go i 0) (m+n) = drift a (drift a (a.go i 0) m) n
    exact ih _

theorem cycle_start (a : Machine) (h : drift a 0 5 = 0) (n : Nat) :
    drift a 0 n = drift a 0 (n%5) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n < 5
    · rw [Nat.mod_eq_of_lt e]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      rw [drift_add,h,ih k (by omega),show (5+k)%5 = k%5 by omega]

theorem cycle_end (a : Machine) (i : Nat)
    (h : drift a i 6 = drift a i 1)
    (u : a.fin (drift a i 5) = a.fin i) (n : Nat) :
    a.fin (drift a i n) = a.fin (drift a i (n%5)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n < 5
    · rw [Nat.mod_eq_of_lt e]
    by_cases g : n = 5
    · subst n; exact u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [drift_add,h,← drift_add,ih (1+k) (by omega),show (6+k)%5 = (1+k)%5 by omega]

theorem read_single (a : Machine) (i x r y : Nat) :
    a.read i (single x r y) = drift a (a.go (drift a i x) (2^r)) y := by
  induction x generalizing i with
  | zero => rfl
  | succ x ih => exact ih (a.go i 0)

end Strip.Scan
