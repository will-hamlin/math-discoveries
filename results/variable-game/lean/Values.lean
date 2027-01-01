import Termination
import Combines

namespace Ostrowski.Rules
open Move

/-- The partial value below box n for any sequence of prices. -/
def val (w x : Board) : Nat → Int
  | 0 => 0
  | n+1 => val w x n + x n * w n

theorem val_ext {f g x : Board} {n : Nat} (h : ∀ u, u < n → f u = g u) :
    val f x n = val g x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [val, val, ih (fun u hu => h u (by omega)), h n (by omega)]

theorem val_add (w x y : Board) (n : Nat) :
    val w (fun u => x u + y u) n = val w x n + val w y n := by
  induction n with
  | zero => simp [val]
  | succ n ih => simp only [val, ih, Int.add_mul]; omega

theorem val_sub (w x y : Board) (n : Nat) :
    val w (fun u => x u - y u) n = val w x n - val w y n := by
  induction n with
  | zero => simp [val]
  | succ n ih => simp only [val, ih, Int.sub_mul]; omega

theorem val_dot (w : Board) (i n : Nat) (b : Int) :
    val w (dot i b) n = if i < n then b * w i else 0 := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val, ih]
    unfold dot
    grind

/-- At b = 0 these are the denominations. At b = 1 they count the
    combining steps in a full expansion tree. -/
def prices (r : Rules) (b : Int) (n : Nat) : Int :=
  match n with
  | 0 => 1 - b
  | i+1 => val (fun u => if h : u < i+1 then prices r b u else 0)
      (r.window i) (i+1) + b
termination_by n

theorem prices_succ (r : Rules) (b : Int) (i : Nat) :
    r.prices b (i+1) = val (r.prices b) (r.window i) (i+1) + b := by
  rw [prices]
  congr 1
  exact val_ext (fun u hu => dif_pos hu)

variable {r : Rules} {x y : Board} {i j n : Nat} {m : Move} {ms : List Move}

theorem window_good (r : Rules) (i : Nat) : Good (r.window i) :=
  fun u => r.need_nonneg (combine i) u

theorem prices_pos (r : Rules) (i : Nat) : 0 < r.prices 0 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [prices]; decide
    | succ i =>
      have nn : ∀ t, t ≤ i → 0 ≤ val (r.prices 0) (r.window i) t := by
        intro t
        induction t with
        | zero => simp [val]
        | succ t prev =>
          intro ht
          rw [val]
          exact Int.add_nonneg (prev (by omega)) (Int.mul_nonneg (r.window_good i t)
            (Int.le_of_lt (ih t (by omega))))
      have pos : 0 < r.window i i := by
        have := r.hc i
        unfold window
        grind
      have := Int.mul_pos pos (ih i (by omega))
      have := nn i (Nat.le_refl _)
      rw [prices_succ, val]
      omega

theorem val_window (w : Board) (h : i < n) :
    val w (r.window i) n = val w (r.window i) (i+1) := by
  induction h with
  | refl => rfl
  | @step n h ih =>
    have z : r.window i n = 0 := by
      unfold window
      grind
    rw [val, z, Int.zero_mul, Int.add_zero]
    exact ih

theorem val_place (r : Rules) (b : Int) (h : i+1 < n) :
    val (r.prices b) (r.change (place i)) n = b := by
  have out : r.give (place i) = dot (i+1) 1 := funext (r.place_give i)
  have inp : r.need (place i) = r.window i := funext (r.place_need i)
  unfold change
  rw [val_sub, inp, out, val_dot, if_pos h, Int.one_mul, prices_succ,
    val_window _ (i := i) (n := n) (by omega)]
  omega

def cost : Move → Nat
  | split 0 => 1
  | split (_+1) => 0
  | combine _ => 1

def work : List Move → Nat
  | [] => 0
  | a :: xs => cost a + work xs

def lastBox : Move → Nat
  | combine i | split i => i

theorem val_step (r : Rules) (b : Int) (x : Board) (m : Move) (p : m ≠ combine 0)
    (h : lastBox m + 1 < n) :
    val (r.prices b) (r.step x m) n = val (r.prices b) x n + (cost m : Int) * b := by
  unfold step
  rw [val_add]
  congr 1
  cases m with
  | combine i =>
    have neq : i ≠ 0 := by simpa using p
    simpa [place, neq, cost] using
      val_place r b (n := n) (i := i) h
  | split j =>
    cases j with
    | zero =>
      simpa [place, cost] using val_place r b (n := n) (i := 0) h
    | succ j =>
      simp only [lastBox] at h
      have d : r.change (split (j+1)) =
          fun u => r.change (place (j+1)) u - r.change (place j) u := by
        funext u
        exact r.difference _ _
      rw [d, val_sub, val_place r b h, val_place r b (by omega)]
      simp [cost]

def Terminal (r : Rules) (x : Board) : Prop := Good x ∧ ∀ m, ¬r.Enabled x m

def run (r : Rules) (x : Board) : List Move → Board
  | [] => x
  | m :: ms => run r (r.step x m) ms

def Complete (r : Rules) (x : Board) (ms : List Move) : Prop :=
  r.Legal x ms ∧ r.Terminal (r.run x ms)

theorem Complete.cons {xs : List Move} (h : r.Complete (r.step x m) xs)
    (e : r.Enabled x m) : r.Complete x (m :: xs) := by
  exact ⟨by rw [Legal]; exact ⟨e, h.1⟩, by rw [run]; exact h.2⟩

theorem Complete.tail (h : r.Complete x (m :: ms)) :
    r.Enabled x m ∧ r.Complete (r.step x m) ms := by
  unfold Complete at h
  rw [Legal, run] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem val_run (l : r.Legal x ms) (b : Int) : ∃ t, ∀ n, t ≤ n →
    val (r.prices b) (r.run x ms) n = val (r.prices b) x n + (work ms : Int)*b := by
  induction ms generalizing x with
  | nil => exact ⟨0, fun n _ => by simp [run, work]⟩
  | cons m ms ih =>
    rw [Legal] at l
    obtain ⟨t, hx⟩ := ih l.2
    refine ⟨t+lastBox m+2, fun n hn => ?_⟩
    rw [run, hx n (by omega), val_step r b _ _ l.1.1 (by omega), work,
      Int.natCast_add, Int.add_mul]
    omega

theorem val_nonneg (r : Rules) (g : Good x) (n : Nat) :
    0 ≤ val (r.prices 0) x n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val]
    exact Int.add_nonneg ih (Int.mul_nonneg (g n) (Int.le_of_lt (r.prices_pos n)))

theorem Terminal.calm (t : r.Terminal x) : r.Calm x := by
  intro u
  exact Int.le_of_not_gt (fun h => t.2 _ (can_split t.1 (j := u) (by omega)))

/-- Terminal digits below n represent strictly less than the nth denomination. -/
theorem Terminal.lower (t : r.Terminal x) (n : Nat) :
    val (r.prices 0) x n < r.prices 0 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [prices, val]; decide
    | succ i =>
      have hole : ∃ u, x u < r.window i u := by
        apply Classical.byContradiction
        intro all
        apply t.2 (place i)
        refine ⟨place_ok _, fun u => ?_⟩
        rw [place_need]
        exact Int.le_of_not_gt (fun lt => all ⟨u, lt⟩)
      obtain ⟨u, hu⟩ := hole
      have win : u ≤ i ∧ i ≤ u + 1 := by
        have := t.1 u
        unfold window at hu
        grind
      have below : val (r.prices 0) x (u+1) < val (r.prices 0) (r.window i) (u+1) := by
        have a := ih u (by omega)
        have z := val_nonneg r (r.window_good i) u
        have more := Int.mul_le_mul_of_nonneg_right (show x u + 1 ≤ r.window i u by omega)
          (Int.le_of_lt (r.prices_pos u))
        rw [Int.add_mul, Int.one_mul] at more
        rw [val, val]
        omega
      have carry : ∀ p, u+1 ≤ p → p ≤ i+1 →
          val (r.prices 0) x p < val (r.prices 0) (r.window i) p := by
        intro p lo
        induction lo with
        | refl => exact fun _ => below
        | @step p le prev =>
          intro up
          have hx := t.calm p
          have cmp : x p ≤ r.window i p := by
            unfold window
            grind
          have := Int.mul_le_mul_of_nonneg_right cmp (Int.le_of_lt (r.prices_pos p))
          have := prev (by omega)
          rw [val, val]
          omega
      rw [prices_succ, Int.add_zero]
      exact carry _ (by omega) (Nat.le_refl _)

theorem Terminal.same_below (a : r.Terminal x) (d : r.Terminal y)
    (eq : val (r.prices 0) x n = val (r.prices 0) y n) :
    ∀ u, u < n → x u = y u := by
  induction n with
  | zero => exact fun _ h => False.elim (by omega)
  | succ n ih =>
    rw [val, val] at eq
    have same : x n = y n := by
      have l := a.lower n
      have m := d.lower n
      have nl := val_nonneg r a.1 n
      have nm := val_nonneg r d.1 n
      have pos := r.prices_pos n
      by_cases lt : x n < y n
      · have h := Int.mul_le_mul_of_nonneg_right (show x n + 1 ≤ y n by omega) (Int.le_of_lt pos)
        rw [Int.add_mul, Int.one_mul] at h
        omega
      by_cases gt : y n < x n
      · have h := Int.mul_le_mul_of_nonneg_right (show y n + 1 ≤ x n by omega) (Int.le_of_lt pos)
        rw [Int.add_mul, Int.one_mul] at h
        omega
      omega
    rw [same] at eq
    intro u hu
    by_cases h : u = n
    · rwa [h]
    · exact ih (by omega) u (by omega)

theorem terminal_unique {zs : List Move} (a : r.Complete x ms) (d : r.Complete x zs) :
    r.run x ms = r.run x zs := by
  obtain ⟨s, v⟩ := val_run a.1 0
  obtain ⟨t, w⟩ := val_run d.1 0
  funext u
  apply Terminal.same_below a.2 d.2 (n := s+t+u+1) _ u (by omega)
  rw [v _ (by omega), w _ (by omega)]
  simp

theorem fixed_work {zs : List Move} (a : r.Complete x ms) (d : r.Complete x zs) :
    work ms = work zs := by
  obtain ⟨s, v⟩ := val_run a.1 1
  obtain ⟨t, w⟩ := val_run d.1 1
  specialize v (s+t) (by omega)
  rw [terminal_unique a d, w _ (by omega), Int.mul_one, Int.mul_one] at v
  omega

end Ostrowski.Rules
