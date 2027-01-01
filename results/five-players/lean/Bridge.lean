import Apart

/-! A board in a certificate omits the same z extra ones at every turn.
    A positive answer to every test below is checked by kernel reduction. -/
namespace Five
open Longest Longest.Move Longest.Rules

def game (k : Nat) : Rules := ⟨1, max 1 k, by decide, by omega⟩
abbrev owns (i j s : Int) : Prop := s % 5 = i ∨ s % 5 = j

abbrev Row := List Nat

def base (a : Row) : Board := fun u => ((a[u]?).getD 0 : Nat)
def plus (z : Nat) (a : Row) : Board := fun u => base a u + start z u

def Win (k : Nat) (i j : Int) (z : Nat) (s : Int) (a : Row) :=
  (game k).Team (owns i j) (plus z a) s

def idx : Move → Nat
  | split i | combine i => i

def pool : List Move :=
  [split 0, split 1, split 2, split 3, split 4, split 5, split 6,
   combine 1, combine 2, combine 3, combine 4, combine 5, combine 6]

def allowed (k : Nat) (a : Row) (m : Move) : Bool :=
  decide (idx m < 7 ∧ m ≠ combine 0) &&
    (List.range 7).all (fun u => decide ((game k).need m u ≤ base a u))

def options (k : Nat) (a : Row) := pool.filter (allowed k a)

def edge (k : Nat) (a : Row) (m : Move) (b : Row) : Bool :=
  decide (a.length ≤ 7 ∧ b.length ≤ 7) && allowed k a m &&
    (List.range 8).all (fun u => decide ((game k).step (base a) m u = base b u))

variable {a b : Row} {z n k u : Nat} {m : Move} {i j s t : Int}

theorem high (ha : a.length ≤ 7) (hu : 7 ≤ u) : base a u = 0 := by
  simp [base, List.getElem?_eq_none (show a.length ≤ u by omega)]

theorem above (h : idx m < u) : (game k).need m u = 0 := by
  cases m <;> simp only [idx] at h <;> simp only [need, window] <;>
    repeat' split
  all_goals omega

theorem far (h : idx m + 1 < u) : (game k).give m u = 0 := by
  cases m <;> simp only [idx] at h <;> simp only [give] <;>
    repeat' split
  all_goals omega

theorem avail (h : allowed k a m = true) : (game k).Enabled (plus z a) m := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1.2, fun u => ?_⟩
  have e : (game k).need m u ≤ base a u := by
    by_cases hu : u < 7
    · exact h.2 u hu
    · rw [above (show idx m < u by have := h.1.1; omega)]
      simp [base]
  have := start_good z u
  unfold plus
  omega

theorem sameStep (z : Nat) (e : edge k a m b = true) :
    (game k).step (plus z a) m = plus z b := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at e
  funext u
  have f : (game k).step (base a) m u = base b u := by
    by_cases hu : u < 8
    · exact e.2 u hu
    · have h := e.1.2
      simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at h
      have l := h.1.1
      rw [step, change, high e.1.1.1 (by omega), high e.1.1.2 (by omega),
        above (by omega), far (by omega)]
      decide
  unfold step at f ⊢
  unfold plus
  omega

theorem inPool (h : idx m < 7) (e : m ≠ combine 0) : m ∈ pool := by
  cases m with
  | split r => simp only [idx] at h; simp [pool]; omega
  | combine r => simp only [idx] at h; simp at e; simp [pool]; omega

theorem exhaustive (ha : a.length ≤ 7) (o : 2 ≤ base a 0 ∨ z = 0)
    (e : (game k).Enabled (plus z a) m) : m ∈ options k a := by
  have bound : idx m < 7 := by
    apply Classical.byContradiction
    intro bad
    have t := e.2 (idx m)
    rw [plus, high ha (by omega), start, dot, if_neg (by omega)] at t
    cases m with
    | split r => simp [idx, need, game] at t
    | combine r =>
      simp only [idx] at bad
      have nz : r ≠ 0 := by omega
      simp [idx, need, window, game, nz] at t
  refine List.mem_filter.mpr ⟨inPool bound e.1, ?_⟩
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨bound, e.1⟩, fun u _ => ?_⟩
  by_cases h : u = 0
  · subst u
    have cost : (game k).need m 0 ≤ 2 := by
      cases m <;> simp only [need, window, game] <;> repeat' split
      all_goals omega
    rcases o with o | hz
    · exact Int.le_trans cost o
    · simpa [plus, start, dot, hz] using e.2 0
  · simpa [plus, start, dot, h] using e.2 u

theorem root (lo : z ≤ n)
    (w : (game k).Team (owns i j) (start n) 0) : Win k i j (n-z) 0 [z] := by
  have eq : plus (n-z) [z] = start n := by
    funext u
    cases u with
    | zero => simp [plus, base, start, dot]; omega
    | succ u => simp [plus, base, start, dot]
  unfold Win
  rwa [eq]

theorem force (m : Move) (b : Row) (w : Win k i j z s a)
    (other : ¬owns i j s) (e : edge k a m b = true) : Win k i j z (s+1) b := by
  have e' := (Bool.and_eq_true _ _).mp e
  exact Team.opponent w other (avail ((Bool.and_eq_true _ _).mp e'.1).2) (sameStep z e)

inductive Block (k : Nat) (i j : Int) (z : Nat) (s : Int) (a : Row) : List Move → Prop
  | nil : Block k i j z s a []
  | cons (m : Move) (b : Row) {ms : List Move} (e : edge k a m b = true)
      (no : ¬Win k i j z (s+1) b) (rest : Block k i j z s a ms) :
      Block k i j z s a (m :: ms)

theorem Block.stop {ms : List Move} (bad : Block k i j z s a ms) (el : m ∈ ms)
    (w : (game k).Team (owns i j) ((game k).step (plus z a) m) (s+1)) : False := by
  induction bad with
  | nil => simp at el
  | cons r b e no _ ih =>
    rcases List.mem_cons.mp el with h | h
    · subst r
      rw [sameStep z e] at w
      exact no w
    · exact ih h

theorem block (ms : List Move) (w : Win k i j z s a) (me : owns i j s)
    (ha : a.length ≤ 7) (o : 2 ≤ base a 0) (es : options k a = ms)
    (bad : Block k i j z s a ms) : False := by
  cases w with
  | done none =>
    apply none (split 0)
    apply can_split
    · intro u
      have := start_good z u
      have pos : 0 ≤ base a u := by simp [base]
      unfold plus
      omega
    · have := start_good z 0
      change (1 : Int) + 1 ≤ base a 0 + start z 0
      omega
  | take _ r e child =>
    apply bad.stop _ child
    rw [← es]
    exact exhaustive ha (.inl o) e
  | wait other => exact other me

theorem clash (p : Win k i j z s a) (q : Win k i j z t a)
    (h : Apart (owns i j) (t-s)) : False := by
  apply disjoint_plays h p
  rw [show s+(t-s) = t by omega]
  exact q

end Five
