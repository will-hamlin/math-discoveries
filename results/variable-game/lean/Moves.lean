import Std

/-! Positive, position-dependent coefficients with no monotonicity hypothesis. Positions are numbered from zero.
The split at zero also represents the first combining rule. -/

namespace Ostrowski

structure Rules where
  c : Nat → Int
  hc : ∀ u, 1 ≤ c u

inductive Move where
  | split (j : Nat)
  | combine (i : Nat)
deriving DecidableEq, Repr

open Move
abbrev Board := Nat → Int

namespace Rules
variable (r : Rules)

def window (i u : Nat) : Int :=
  (if u = i then r.c i else 0) + (if u = i-1 then 1 else 0)

def need (m : Move) (u : Nat) : Int :=
  match m with
  | split j => if j = u then r.c j + 1 else 0
  | combine i => r.window i u

def give (m : Move) (u : Nat) : Int :=
  match m with
  | split j =>
    (if u = j + 1 then 1 else 0) +
    (if 0 < j ∧ u = j-1 then r.c (j-1) - 1 else 0) +
    (if 0 < j ∧ u = j-2 then 1 else 0)
  | combine i => if u = i + 1 then 1 else 0

def change (m : Move) (u : Nat) := r.give m u - r.need m u
def step (x : Board) (m : Move) : Board := fun u => x u + r.change m u

def Enabled (x : Board) (m : Move) : Prop :=
  m ≠ combine 0 ∧ ∀ u, r.need m u ≤ x u

def Legal (x : Board) : List Move → Prop
  | [] => True
  | m :: ms => r.Enabled x m ∧ Legal (r.step x m) ms

def Best (x : Board) (ms : List Move) : Prop :=
  r.Legal x ms ∧ ∀ zs, r.Legal x zs → zs.length ≤ ms.length

def Good (x : Board) : Prop := ∀ u, 0 ≤ x u
def Calm (x : Board) : Prop := ∀ u, x u ≤ r.c u

theorem need_nonneg (m : Move) (u : Nat) : 0 ≤ r.need m u := by
  cases m with
  | split j =>
    have := r.hc j
    simp only [need]; split <;> omega
  | combine i =>
    have := r.hc i
    simp only [need,window]; split <;> split <;> omega

theorem give_nonneg (m : Move) (u : Nat) : 0 ≤ r.give m u := by
  cases m with
  | split j =>
    have := r.hc (j-1)
    simp only [give]
    grind
  | combine i => simp only [give]; split <;> omega

variable {r} {x : Board} {m : Move} {i j : Nat} {ms : List Move}

theorem Enabled.good (h : r.Enabled x m) : Good x := by
  intro u
  exact Int.le_trans (r.need_nonneg m u) (h.2 u)

theorem Enabled.after (h : r.Enabled x m) : Good (r.step x m) := by
  intro u
  have := h.2 u
  have := r.give_nonneg m u
  unfold step change
  omega

theorem Best.head (h : r.Best x (m :: ms)) : r.Enabled x m :=
  by
    have p := h.1
    rw [Legal] at p
    exact p.1

theorem Best.tail (h : r.Best x (m :: ms)) : r.Best (r.step x m) ms := by
  have p := h.1
  rw [Legal] at p
  refine ⟨p.2, fun zs hz => ?_⟩
  have t := h.2 (m :: zs) (by rw [Legal]; exact ⟨p.1, hz⟩)
  simpa using t

theorem Best.reorder (h : r.Best x ms) {zs : List Move} (p : ms.Perm zs)
    (e : r.Legal x zs) : r.Best x zs :=
  ⟨e, fun ws hw => p.length_eq ▸ h.2 ws hw⟩

theorem can_split (g : Good x) (b : r.c j + 1 ≤ x j) : r.Enabled x (split j) := by
  refine ⟨by simp, fun u => ?_⟩
  simp only [need]
  split
  · next e => exact e ▸ b
  · exact g u

theorem Enabled.high (e : r.Enabled x (split j)) : r.c j + 1 ≤ x j := by
  simpa [need] using e.2 j

def place (i : Nat) := if i = 0 then split 0 else combine i

theorem place_need (r : Rules) (i u : Nat) : r.need (place i) u = r.window i u := by
  unfold place
  split
  · subst i
    simp only [need, window]
    grind
  · rfl

theorem place_give (r : Rules) (i u : Nat) :
    r.give (place i) u = if u = i+1 then 1 else 0 := by
  unfold place
  split
  · subst i
    simp only [give]
    grind
  · rfl

theorem place_ok (i : Nat) : place i ≠ combine 0 := by
  unfold place
  split <;> simp_all

def shift (r : Rules) (j u : Nat) :=
  match j with
  | 0 => (0 : Int)
  | i+1 => r.change (place i) u

theorem difference (r : Rules) (j u : Nat) :
    r.change (split j) u = r.shift (j+1) u - r.shift j u := by
  cases j with
  | zero => simp [shift, place]
  | succ j =>
    simp only [shift, change, place_need, place_give]
    simp only [give, need, window]
    grind (splits := 20)

end Rules
end Ostrowski
