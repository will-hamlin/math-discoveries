import Moves


/-! Each split loses exactly one unit of potential. A combine in box j
loses j+1. This remains true if split moves increase the coin count. -/
namespace Ostrowski.Rules
open Move

def weight (r : Rules) : Nat → Int
  | 0 => 4
  | 1 => (r.c 0 + 1) * 4 - 1
  | i+2 => r.c (i+1) * weight r (i+1) + weight r i - ((i : Int) + 2)

theorem weight_bound (r : Rules) (i : Nat) : (i : Int)+3 ≤ r.weight i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => simp [weight]
    | 1 => have := r.hc 0; rw [weight]; omega
    | i+2 =>
      have a := ih i (by omega)
      have b := ih (i+1) (by omega)
      have v := Int.mul_le_mul_of_nonneg_right (r.hc (i+1))
        (show 0 ≤ r.weight (i+1) by omega)
      rw [Int.one_mul] at v
      rw [weight]
      omega

def mass (r : Rules) (x : Board) : Nat → Int
  | 0 => 0
  | n+1 => mass r x n + x n * r.weight n

theorem mass_mono (r : Rules) {x : Board} (g : Good x) {a b : Nat} (h : a ≤ b) :
    r.mass x a ≤ r.mass x b := by
  induction h with
  | refl => exact Int.le_refl _
  | @step t h ih =>
    rw [mass]
    exact Int.le_trans ih (Int.le_add_of_nonneg_right
      (Int.mul_nonneg (g _) (show 0 ≤ r.weight t by have := r.weight_bound t; omega)))

theorem mass_add (r : Rules) (x y : Board) (n : Nat) :
    r.mass (fun u => x u + y u) n = r.mass x n + r.mass y n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp only [mass, ih, Int.add_mul]; omega

theorem mass_sub (r : Rules) (x y : Board) (n : Nat) :
    r.mass (fun u => x u - y u) n = r.mass x n - r.mass y n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp only [mass, ih, Int.sub_mul]; omega

def dot (i : Nat) (b : Int) : Board := fun u => if u = i then b else 0

theorem mass_dot (r : Rules) (i n : Nat) (b : Int) :
    r.mass (dot i b) n = if i < n then b * r.weight i else 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, ih]
    unfold dot
    grind

theorem place_mass (r : Rules) (i n : Nat) (h : i+1 < n) :
    r.mass (r.change (place i)) n = -((i : Int)+1) := by
  have one : r.change (place i) =
      fun u => dot (i+1) 1 u - (dot i (r.c i) u + dot (i-1) 1 u) := by
    funext u
    simp only [change, place_need, place_give, dot, window]
  rw [one, mass_sub, mass_add, mass_dot, mass_dot, mass_dot, if_pos h,
    if_pos (show i < n by omega), if_pos (show i-1 < n by omega), Int.one_mul, Int.one_mul]
  cases i with
  | zero => simp only [weight, Nat.zero_sub]; omega
  | succ i =>
    rw [weight.eq_3, Nat.succ_sub_one]
    omega

theorem split_mass (r : Rules) (j n : Nat) (h : j+1 < n) :
    r.mass (r.change (split j)) n = -1 := by
  cases j with
  | zero => exact r.place_mass 0 n h
  | succ j =>
    have m : r.change (split (j+1)) =
        fun u => r.change (place (j+1)) u - r.change (place j) u :=
      funext (r.difference (j+1))
    rw [m, mass_sub, place_mass _ _ _ h, place_mass _ _ _ (by omega)]
    omega

end Ostrowski.Rules



namespace Ostrowski.Rules
open Move
variable {r : Rules} {x : Board} {m : Move}

def Budget (r : Rules) (x : Board) (b : Nat) : Prop := ∀ n, r.mass x n ≤ (b : Int)

theorem finite_budget (r : Rules) (g : Good x) (fin : ∃ t, ∀ u, t ≤ u → x u = 0) :
    ∃ b, r.Budget x b := by
  obtain ⟨t, h⟩ := fin
  refine ⟨(r.mass x t).toNat, fun n => ?_⟩
  have m : r.mass x n ≤ r.mass x t := by
    by_cases le : n ≤ t
    · exact r.mass_mono g le
    have lt : t ≤ n := by omega
    induction lt with
    | refl => exact Int.le_refl _
    | step hk ih =>
      rw [mass, h _ hk, Int.zero_mul, Int.add_zero]
      rename_i m
      by_cases e : m = t
      · rw [e]
        exact Int.le_refl _
      · exact ih (by omega)
  omega

def start (n : Nat) : Board := dot 0 n

theorem start_good (n : Nat) : Good (start n) := by
  intro u
  simp only [start, dot]
  split <;> omega

theorem start_budget (r : Rules) (n : Nat) : r.Budget (start n) (4*n) := by
  intro t
  unfold start
  rw [mass_dot]
  simp only [weight]
  split <;> simp <;> omega

theorem Budget.drop {b : Nat} (f : r.Budget x b) (e : r.Enabled x m) :
    0 < b ∧ r.Budget (r.step x m) (b-1) := by
  have paid : ∀ n, r.mass (r.step x m) n < (b : Int) := by
    intro n
    have aux : ∃ t, n ≤ t ∧ r.mass (r.change m) t < 0 := by
      cases m with
      | split j =>
        refine ⟨n+j+2, by omega, ?_⟩
        rw [split_mass _ _ _ (by omega)]
        decide
      | combine i =>
        have p : place i = combine i := if_neg (fun z => e.1 (by rw [z]))
        refine ⟨n+i+2, by omega, ?_⟩
        rw [← p, place_mass _ _ _ (by omega)]
        omega
    obtain ⟨t, le, low⟩ := aux
    have lower := r.mass_mono e.after le
    have := f t
    have add : r.mass (r.step x m) t = r.mass x t + r.mass (r.change m) t := r.mass_add _ _ _
    rw [add] at lower
    omega
  have h := paid 0
  rw [mass] at h
  refine ⟨by omega, fun n => ?_⟩
  have := paid n
  omega

theorem length_bound {b : Nat} {ms : List Move} (f : r.Budget x b) (l : r.Legal x ms) :
    ms.length ≤ b := by
  induction ms generalizing x b with
  | nil => simp
  | cons m ms ih =>
    rw [Legal] at l
    obtain ⟨p, low⟩ := f.drop l.1
    have := ih low l.2
    simp only [List.length_cons]
    omega

theorem best_exists {b : Nat} (r : Rules) (f : r.Budget x b) :
    ∃ ms, r.Best x ms := by
  have h : ∀ ms, r.Legal x ms → ms.length ≤ b := fun _ => length_bound f
  clear f
  induction b with
  | zero => exact ⟨[], by rw [Legal]; trivial, h⟩
  | succ b ih =>
    by_cases hit : ∃ ms, r.Legal x ms ∧ ms.length = b+1
    · obtain ⟨ms, p, e⟩ := hit
      exact ⟨ms, p, fun zs hz => by rw [e]; exact h zs hz⟩
    · apply ih
      intro ms p
      have := h ms p
      have : ms.length ≠ b+1 := fun eq => hit ⟨ms, p, eq⟩
      omega

end Ostrowski.Rules
