import Missing

namespace Four
open PrefixCount

/-- Sum the function at 0,1,...,n−1, with a useful rule at each end. -/
def total (n : Nat) (g : Nat → Nat) : Nat :=
  ((List.range n).map g).sum

@[simp] theorem total_zero (g : Nat → Nat) : total 0 g = 0 := rfl

theorem total_succ (n : Nat) (g : Nat → Nat) :
    total (n+1) g = total n g + g n := by
  simp [total, List.range_succ, List.sum_append]

theorem total_head (n : Nat) (g : Nat → Nat) :
    total (n+1) g = g 0 + total n (fun i => g (i+1)) := by
  induction n with
  | zero => rw [total_succ, total_zero, total_zero]; omega
  | succ n ih =>
    rw [total_succ, ih, total_succ]
    omega

theorem total_mono {n : Nat} {g h : Nat → Nat} (f : ∀ i < n, g i ≤ h i) :
    total n g ≤ total n h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, total_succ]
    exact Nat.add_le_add (ih (fun i hi => f i (by omega))) (f n (by omega))

theorem total_eq {n : Nat} {g h : Nat → Nat} (f : ∀ i < n, g i = h i) :
    total n g = total n h :=
  Nat.le_antisymm (total_mono (fun i hi => Nat.le_of_eq (f i hi)))
    (total_mono (fun i hi => Nat.le_of_eq (f i hi).symm))

theorem total_add_one (n : Nat) (g : Nat → Nat) :
    total n (fun i => g i + 1) = total n g + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, ih, total_succ]
    omega

/-- The slice bounds 0,1,2,...,2,1 add to at most n²/4. -/
def tent (n : Nat) := total n (fun c => min c (n-c))

theorem tent_step (n : Nat) : tent (n+2) = tent n + n + 1 := by
  unfold tent
  rw [total_head, total_succ]
  have h : total n (fun i => min (i+1) (n+2-(i+1))) =
      total n (fun i => min i (n-i) + 1) := total_eq (by intros; omega)
  rw [h, total_add_one]
  omega

theorem tent_bound (n : Nat) : 4 * tent n ≤ n*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have h := ih k (by omega)
      rw [tent_step, Nat.add_mul k 2 _, Nat.mul_add k k 2]
      omega

/-- Count the valid prefixes by summing, for each c, the number of b values. -/
def triangle (n : Nat) := total n (fun i => n-i)

theorem triangle_area (n : Nat) : 2 * triangle n = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold triangle at *
    rw [total_head]
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [Nat.add_mul n 1 _, Nat.mul_add n (n+1) 1]
    omega

noncomputable def wide (a c : Nat) := (choices a c c (a+1)).length
noncomputable def good (a : Nat) := total (a+1) (wide a)
noncomputable def narrow (a c : Nat) := (choices a c (c+1) a).length
noncomputable def strictGood (a : Nat) := total (a-2) (fun i => narrow a (i+1))

/-- All a ≥ b ≥ c ≥ 0, including the possible extension d=0. -/
theorem all_prefixes (a : Nat) :
    total (a+1) (fun c => (interval c (a+1)).length) = triangle (a+1) := by
  simp [triangle]

/-- All a > b > c > 0. The available d still range from 0 through c. -/
theorem strict_prefixes (a : Nat) :
    total (a-2) (fun i => (interval (i+2) a).length) = triangle (a-2) := by
  apply total_eq
  intro i _
  rw [length_interval]
  omega

theorem slice_bound {a c : Nat} (ha : 4 ≤ a) (cp : 1 ≤ c) (ca : c < a) :
    wide a c ≤ min c (a-c) :=
  Nat.le_min.mpr ⟨by_last_sharp (by omega) (Nat.le_refl c) cp (.inl ha), by_second cp ca⟩

theorem top_three : wide 3 3 = 0 := by
  have h : choices 3 3 3 4 = [] := by
    cases e : choices 3 3 3 4 with
    | nil => rfl
    | cons b xs =>
      have m : b ∈ choices 3 3 3 4 := by rw [e]; simp
      obtain ⟨u, l⟩ := mem_choices.mp m
      have : b = 3 := by omega
      subst b
      exact False.elim (no_three l)
  simp [wide, h]

theorem extension_bound {a : Nat} (ha : 3 ≤ a) :
    4 * good a ≤ a*a + 8 := by
  by_cases e : a = 3
  · subst a
    have h0 : wide 3 0 ≤ 1 := baseline (Nat.le_refl 0)
    have h1 : wide 3 1 ≤ 2 := baseline (Nat.le_refl 1)
    have h2 : wide 3 2 ≤ 3-2 := by_second (by decide) (by decide)
    have h3 := top_three
    simp only [good, total_succ, total_zero]
    omega
  match a with
  | 0 => omega
  | n+1 =>
    have s : total n (fun i => wide (n+1) (i+1)) ≤
        total n (fun i => min (i+1) (n+1-(i+1))) :=
      total_mono (by intro i hi; apply slice_bound <;> omega)
    have h0 : wide (n+1) 0 ≤ 1 := baseline (Nat.le_refl 0)
    have hn : wide (n+1) (n+1) ≤ n+1+1-(n+1) := room
    have h := tent_bound (n+1)
    unfold tent at h
    rw [total_head] at h
    unfold good
    rw [total_succ, total_head]
    omega

theorem strict_bound {a : Nat} (ha : 3 ≤ a) :
    4 * strictGood a ≤ (a-2)*(a-2) := by
  have h : strictGood a ≤ tent (a-2) := by
    have shift : total (a-2) (fun i => min (i+1) (a-2-(i+1))) = tent (a-2) := by
      have h := total_head (a-2) (fun i => min i (a-2-i))
      rw [total_succ] at h
      unfold tent
      omega
    rw [← shift]
    apply total_mono
    intro i hi
    have u : narrow a (i+1) ≤ a-1-(i+1+1) := by_second_strict (by omega)
    by_cases h4 : 4 ≤ a
    · have v : narrow a (i+1) ≤ i+1 := by_last_sharp ha (by omega) (by omega) (.inl h4)
      omega
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (tent_bound _)

theorem majority {a : Nat} (ha : 3 ≤ a) : 2 * good a < triangle (a+1) := by
  have b := extension_bound ha
  have t := triangle_area (a+1)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at t
  omega

theorem strict_majority {a : Nat} (ha : 3 ≤ a) :
    2 * strictGood a < triangle (a-2) := by
  have b := strict_bound ha
  have t := triangle_area (a-2)
  rw [Nat.mul_add] at t
  omega

end Four
