import Std

/-!
Four-row Chomp. The first row contains the poison at its left endpoint.
A safe bite shortens one row and truncates every subsequent row.
-/

namespace Four

def Losing (a b c d : Nat) : Prop :=
  (∀ t, 0 < t → t < a → ¬ Losing t (min b t) (min c t) (min d t)) ∧
  (∀ t, t < b → ¬ Losing a t (min c t) (min d t)) ∧
  (∀ t, t < c → ¬ Losing a b t (min d t)) ∧
  (∀ t, t < d → ¬ Losing a b c t)
termination_by a + b + c + d
decreasing_by all_goals omega

variable {a b c d t u : Nat}

theorem first (h : Losing a b c d) (pos : 0 < t) (lt : t < a) :
    ¬ Losing t (min b t) (min c t) (min d t) := by
  rw [Losing] at h
  exact h.1 t pos lt

theorem second (h : Losing a b c d) (lt : t < b) :
    ¬ Losing a t (min c t) (min d t) := by
  rw [Losing] at h
  exact h.2.1 t lt

theorem third (h : Losing a b c d) (lt : t < c) :
    ¬ Losing a b t (min d t) := by
  rw [Losing] at h
  exact h.2.2.1 t lt

theorem fourth (h : Losing a b c d) (lt : t < d) :
    ¬ Losing a b c t := by
  rw [Losing] at h
  exact h.2.2.2 t lt

/-- Any two candidate second rows are comparable by a single legal move. -/
theorem second_unique {b' : Nat} (cb : c ≤ b) (cb' : c ≤ b') (dc : d ≤ c)
    (h : Losing a b c d) (h' : Losing a b' c d) : b = b' := by
  by_cases lt : b < b'
  · have bad := second h' lt
    rw [Nat.min_eq_left cb, Nat.min_eq_left (by omega : d ≤ b)] at bad
    contradiction
  by_cases gt : b' < b
  · have bad := second h gt
    rw [Nat.min_eq_left cb', Nat.min_eq_left (by omega : d ≤ b')] at bad
    contradiction
  omega

theorem first_unique {x : Nat} (pos : a > 0) (pos' : x > 0)
    (ba : b ≤ a) (bx : b ≤ x) (cb : c ≤ b) (dc : d ≤ c)
    (h : Losing a b c d) (h' : Losing x b c d) : a = x := by
  by_cases lt : a < x
  · have bad := first h' pos lt
    rw [Nat.min_eq_left ba, Nat.min_eq_left (by omega : c ≤ a),
        Nat.min_eq_left (by omega : d ≤ a)] at bad
    contradiction
  by_cases gt : x < a
  · have bad := first h pos' gt
    rw [Nat.min_eq_left bx, Nat.min_eq_left (by omega : c ≤ x),
        Nat.min_eq_left (by omega : d ≤ x)] at bad
    contradiction
  omega

theorem third_unique {c' : Nat} (dc : d ≤ c) (dc' : d ≤ c')
    (h : Losing a b c d) (h' : Losing a b c' d) : c = c' := by
  by_cases lt : c < c'
  · have bad := third h' lt
    rw [Nat.min_eq_left dc] at bad
    contradiction
  by_cases gt : c' < c
  · have bad := third h gt
    rw [Nat.min_eq_left dc'] at bad
    contradiction
  omega

theorem fourth_unique {d' : Nat} (h : Losing a b c d)
    (h' : Losing a b c d') : d = d' := by
  by_cases lt : d < d'
  · exact False.elim (fourth h' lt h)
  by_cases gt : d' < d
  · exact False.elim (fourth h gt h')
  omega

def Extends (a b c : Nat) := ∃ d ≤ c, Losing a b c d

/-- An executable game tree for checking the small cases. -/
def test : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n+1, p, q, r, s =>
    ((List.range p).all fun x => x == 0 || !(test n x (min q x) (min r x) (min s x))) &&
    ((List.range q).all fun x => !(test n p x (min r x) (min s x))) &&
    ((List.range r).all fun x => !(test n p q x (min s x))) &&
    ((List.range s).all fun x => !(test n p q r x))

theorem test_correct {n : Nat} (ha : a > 0) (h : a+b+c+d ≤ n) :
    test n a b c d = true ↔ Losing a b c d := by
  induction n generalizing a b c d with
  | zero => omega
  | succ n ih =>
    rw [test, Losing]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, and_assoc]
    constructor
    · rintro ⟨f, g, j, k⟩
      refine ⟨fun t ht lt z => ?_, fun t lt z => ?_, fun t lt z => ?_, fun t lt z => ?_⟩
      · exact ((f t lt).resolve_left (by omega)) ((ih ht (by omega)).mpr z)
      · exact g t lt ((ih ha (by omega)).mpr z)
      · exact j t lt ((ih ha (by omega)).mpr z)
      · exact k t lt ((ih ha (by omega)).mpr z)
    · rintro ⟨f, g, j, k⟩
      refine ⟨fun t lt => ?_, fun t lt z => ?_, fun t lt z => ?_, fun t lt z => ?_⟩
      · by_cases e : t = 0
        · exact .inl e
        · exact .inr (fun z => f t (by omega) lt ((ih (by omega) (by omega)).mp z))
      · exact g t lt ((ih ha (by omega)).mp z)
      · exact j t lt ((ih ha (by omega)).mp z)
      · exact k t lt ((ih ha (by omega)).mp z)

theorem small {a b c d : Nat} (ha : 0 < a)
    (h : test (a+b+c+d) a b c d = true) : Losing a b c d :=
  (test_correct ha (Nat.le_refl _)).mp h

theorem seven : Losing 2 2 2 1 := small (by decide) (by decide +kernel)

end Four
