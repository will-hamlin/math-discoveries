import Moves

/-! Uniform termination on every finite nonnegative board. -/
namespace Longest.Rules
open Move

def weight (u : Nat) : Int := 2 * (u : Int) + 4 + (if u = 1 then 1 else 0)

theorem weight_pos (u : Nat) : 0 < weight u := by
  unfold weight
  split <;> omega

def mass (x : Board) : Nat → Int
  | 0 => 0
  | n+1 => mass x n + x n * weight n

theorem mass_dominates {x : Board} (g : Good x) {u n : Nat} (lt : u < n) :
    x u * weight u ≤ mass x n := by
  have nn : ∀ m, 0 ≤ mass x m := by
    intro m
    induction m with
    | zero => simp [mass]
    | succ m ih =>
      rw [mass]
      exact Int.add_nonneg ih (Int.mul_nonneg (g m) (Int.le_of_lt (weight_pos _)))
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mass]
    by_cases eq : u = n
    · subst u
      have := nn n
      omega
    · have := ih (by omega)
      have := Int.mul_nonneg (g n) (Int.le_of_lt (weight_pos n))
      omega

theorem mass_mono {x : Board} (g : Good x) {a b : Nat} (h : a ≤ b) :
    mass x a ≤ mass x b := by
  induction h with
  | refl => exact Int.le_refl _
  | step h ih =>
    rw [mass]
    exact Int.le_trans ih (Int.le_add_of_nonneg_right
      (Int.mul_nonneg (g _) (Int.le_of_lt (weight_pos _))))

theorem mass_add (x y : Board) (n : Nat) :
    mass (fun u => x u + y u) n = mass x n + mass y n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp only [mass, ih, Int.add_mul]; omega

theorem mass_sub (x y : Board) (n : Nat) :
    mass (fun u => x u - y u) n = mass x n - mass y n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp only [mass, ih, Int.sub_mul]; omega

def dot (i : Nat) (b : Int) : Board := fun u => if u = i then b else 0

theorem mass_dot (i n : Nat) (b : Int) :
    mass (dot i b) n = if i < n then b * weight i else 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, ih]
    unfold dot
    grind

variable {r : Rules} {i j n : Nat} {x : Board} {m : Move}

theorem step_mass (r : Rules) (x : Board) (m : Move) (n : Nat) :
    mass (r.step x m) n = mass x n + mass (r.give m) n - mass (r.need m) n := by
  unfold step change
  rw [mass_add, mass_sub]
  omega

theorem need_two (r : Rules) (i : Nat) (h : i+2 ≤ n) :
    weight i + weight (i+1) ≤ mass (r.need (combine (i+1))) n := by
  have hk := r.hk
  have hc := r.hc
  have e : Good (r.need (combine (i+1))) := r.need_nonneg _
  have l : 1 ≤ r.need (combine (i+1)) i := by
    simp only [need, window]
    grind
  have hi : 1 ≤ r.need (combine (i+1)) (i+1) := by
    simp only [need, window]
    grind
  have ml := mass_dominates e (u := i) (n := i+1) (by omega)
  have left := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt (weight_pos i))
  have right := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt (weight_pos (i+1)))
  have up := mass_mono e h
  rw [mass] at up
  simp only [Int.one_mul] at left right
  omega

theorem combine_drop (r : Rules) (i : Nat) (h : i+2 < n) :
    mass (r.give (combine (i+1))) n < mass (r.need (combine (i+1))) n := by
  change mass (dot (i+2) 1) n < _
  rw [mass_dot, if_pos h, Int.one_mul]
  apply Int.lt_of_lt_of_le _ (need_two r i (by omega))
  unfold weight
  grind

theorem split_give (r : Rules) (j : Nat) :
    r.give (split j) =
      fun u => dot (j+1) 1 u + dot 0 (if j = r.k then 1 else 0) u +
        dot (j-r.k-1) (if r.k < j then r.c else 0) u := by
  funext u
  simp only [give, dot]
  grind

theorem split_drop (r : Rules) (j : Nat) (h : j+1 < n) :
    mass (r.give (split j)) n < mass (r.need (split j)) n := by
  have ne : r.need (split j) = dot j (r.c+1) := by
    funext u
    simp [need, dot, eq_comm]
  rw [split_give, ne, mass_add, mass_add, mass_dot, mass_dot, mass_dot, mass_dot,
    if_pos h, if_pos (show 0 < n by omega), if_pos (show j-r.k-1 < n by omega),
    if_pos (show j < n by omega), Int.add_mul, Int.one_mul, Int.one_mul]
  have hc := r.hc
  have hk := r.hk
  by_cases big : r.k < j
  · rw [if_pos big, if_neg (show j ≠ r.k by omega), Int.zero_mul]
    have gap : 3 ≤ weight j - weight (j-r.k-1) := by
      unfold weight
      grind
    have paid := Int.mul_le_mul_of_nonneg_right hc (show 0 ≤ weight j - weight (j-r.k-1) by omega)
    rw [Int.one_mul, Int.mul_sub] at paid
    have top : weight (j+1) ≤ weight j + 2 := by
      unfold weight
      grind
    omega
  · rw [if_neg big, Int.zero_mul]
    have paid := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt (weight_pos j))
    rw [Int.one_mul] at paid
    have strict : weight (j+1) + (if j = r.k then 1 else 0) * weight 0 + 0 <
        weight j + weight j := by
      unfold weight
      grind
    omega

/-- A bound on all partial sums suffices, so no board-size cutoff is needed. -/
def Budget (x : Board) (b : Nat) : Prop := ∀ n, mass x n ≤ (b : Int)

theorem finite_budget (g : Good x) (fin : ∃ t, ∀ u, t ≤ u → x u = 0) :
    ∃ b, Budget x b := by
  obtain ⟨t, h⟩ := fin
  refine ⟨(mass x t).toNat, fun n => ?_⟩
  have m : mass x n ≤ mass x t := by
    by_cases le : n ≤ t
    · exact mass_mono g le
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

theorem start_budget (n : Nat) : Budget (start n) (4*n) := by
  intro t
  unfold start
  rw [mass_dot]
  simp only [weight]
  split <;> simp <;> omega

theorem Budget.drop {b : Nat} (f : Budget x b) (e : r.Enabled x m) :
    0 < b ∧ Budget (r.step x m) (b-1) := by
  have paid : ∀ n, mass (r.step x m) n < (b : Int) := by
    intro n
    have aux : ∃ t, n ≤ t ∧ mass (r.give m) t < mass (r.need m) t := by
      cases m with
      | split j => exact ⟨n+j+2, by omega, split_drop _ _ (by omega)⟩
      | combine i =>
        have : 0 < i := Nat.pos_of_ne_zero (fun z => e.1 (by rw [z]))
        cases i with
        | zero => omega
        | succ i => exact ⟨n+i+3, by omega, combine_drop _ _ (by omega)⟩
    obtain ⟨t, le, low⟩ := aux
    have lower := mass_mono e.after le
    have := f t
    rw [step_mass r x m t] at lower
    omega
  have h := paid 0
  rw [mass] at h
  refine ⟨by omega, fun n => ?_⟩
  have := paid n
  omega

theorem length_bound {b : Nat} {ms : List Move} (f : Budget x b) (l : r.Legal x ms) :
    ms.length ≤ b := by
  induction ms generalizing x b with
  | nil => simp
  | cons m ms ih =>
    rw [Legal] at l
    obtain ⟨p, low⟩ := f.drop l.1
    have := ih low l.2
    simp only [List.length_cons]
    omega

theorem best_exists {b : Nat} (r : Rules) (f : Budget x b) :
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

end Longest.Rules
