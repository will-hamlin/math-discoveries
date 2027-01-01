import Missing

/-! A separate obstruction for long first rows. -/
namespace Four
open PrefixCount

private def cap (t : Nat) (s : Nat × Nat × Nat) :=
  Losing t (min s.1 t) (min s.2.1 t) (min s.2.2 t)

private theorem cap_order {s : Nat × Nat × Nat} {t u : Nat} (ht : 0 < t)
    (a : cap t s) (b : cap u s) : ¬ t < u := by
  intro lt
  have bad := first b ht lt
  rw [show min (min s.1 u) t = min s.1 t by omega,
      show min (min s.2.1 u) t = min s.2.1 t by omega,
      show min (min s.2.2 u) t = min s.2.2 t by omega] at bad
  exact bad a

/-- Code a square outside the first row by its index in the concatenation
of the three remaining rows. -/
private def bite (b c d i : Nat) : Nat × Nat × Nat :=
  if i < b then (i, min c i, min d i)
  else if i < b + c then (b, i-b, min d (i-b))
  else (b, c, i-(b+c))

private theorem answer_cut {a b c d t : Nat} (h : Losing a b c d)
    (ht : 0 < t) (lt : t < a) :
    ∃ i, 0 ≤ i ∧ i < b+c+d ∧ cap t (bite b c d i) := by
  classical
  by_cases yes : ∃ i, 0 ≤ i ∧ i < b+c+d ∧ cap t (bite b c d i)
  · exact yes
  exfalso
  apply first h ht lt
  rw [Losing]
  refine ⟨fun u hu lu z => ?_, fun i hi z => ?_, fun i hi z => ?_, fun i hi z => ?_⟩
  · rw [show min (min b t) u = min b u by omega,
        show min (min c t) u = min c u by omega,
        show min (min d t) u = min d u by omega] at z
    exact first h hu (by omega) z
  · apply yes
    refine ⟨i, by omega, by omega, ?_⟩
    simp only [cap, bite, if_pos (show i < b by omega)]
    rw [show min i t = i by omega,
        show min (min c i) t = min (min c t) i by omega,
        show min (min d i) t = min (min d t) i by omega]
    exact z
  · apply yes
    refine ⟨b+i, by omega, by omega, ?_⟩
    simp only [cap, bite, if_neg (show ¬ b+i < b by omega),
      if_pos (show b+i < b+c by omega), Nat.add_sub_cancel_left]
    rw [show min i t = i by omega, show min (min d i) t = min (min d t) i by omega]
    exact z
  · apply yes
    refine ⟨b+c+i, by omega, by omega, ?_⟩
    simp only [cap, bite, if_neg (show ¬ b+c+i < b by omega),
      if_neg (show ¬ b+c+i < b+c by omega), Nat.add_sub_cancel_left]
    rw [show min i t = i by omega]
    exact z

/-- Every safe first-row bite needs its own distinct reply square. -/
theorem reach {a b c d : Nat} (h : Losing a b c d) : a ≤ b+c+d+1 := by
  have bound : a-1 ≤ b+c+d-0 := by
    apply interval_bound (fun t i => cap t (bite b c d i))
    · exact fun _ ht lt => answer_cut h ht lt
    · intro t u i ht _ hu _ _ _ x y
      have := cap_order ht x y
      have := cap_order hu y x
      omega
  omega

theorem too_long {a b c : Nat} (h : b+2*c+1 < a) : ¬ Extends a b c := by
  rintro ⟨d, hd, p⟩
  have := reach p
  omega

/-- All three input lengths and their differences can grow together. -/
theorem scaled (n : Nat) (h : 2 ≤ n) : ¬ Extends (9*n) (4*n) (2*n) :=
  too_long (by omega)

end Four
