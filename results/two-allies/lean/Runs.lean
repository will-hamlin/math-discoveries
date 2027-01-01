import Windows

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}
variable {p i z : Int}

theorem separated_loss (h : 6 ≤ p) (c : r.c = 1)
    (ap : Apart (Pair p i j) 1) (high : 16 ≤ z) :
    ¬r.Team (Pair p i j) (start z.toNat) 0 := by
  intro u
  have eq : r.base = 2 := by rw [base,c];decide
  rcases separated_schedule (i := i) (j := j) h with v|v
  · obtain ⟨s,l,a,g⟩ := v
    obtain ⟨w,t₁,x₁,b⟩ := start_later (m := 4) c u l (by decide) (by omega)
    exact shortcut (m := 2) ap (by decide) (by decide) g t₁ x₁
      (by rw [eq];omega) (by rw [eq];have := x₁ 1;omega)
  · obtain ⟨s,l,a,g,g'⟩ := v
    obtain ⟨w,t₁,x₁,b⟩ := start_later (m := 8) c u l (by decide) (by omega)
    obtain ⟨v,t₂,x₂,m,y⟩ := growth ap (by decide) (by rw [eq];exact g) t₁ x₁
      (by rw [eq];omega)
    rw [eq] at t₂ m
    exact shortcut (m := 1) ap (by decide) (by decide) g' t₂ x₂
      (by rw [eq];omega) (by rw [eq];have := x₁ 1;omega)

theorem six_run (c : r.c = 1) (ap : Apart owns 2)
    (u : r.Team owns (start z.toNat) 0) (l : 0 ≤ s)
    (high : 2*s+8 ≤ z) (g : Gap owns s 6) : False := by
  have eq : r.base = 2 := by rw [base,c];decide
  obtain ⟨w,t₁,x₁,b⟩ := start_later (m := 8) c u l (by decide) high
  exact shortcut (m := 4) ap (by decide) (by decide) g t₁ x₁
      (by rw [eq];omega) (by rw [eq];have := x₁ 1;omega)

theorem two_fives (c : r.c = 1) (ap : Apart owns 2)
    (u : r.Team owns (start z.toNat) 0) (l : 0 ≤ s)
    (high : 2*s+20 ≤ z) (g : Gap owns s 5) (g' : Gap owns (s+7) 5) : False := by
  have eq : r.base = 2 := by rw [base,c];decide
  obtain ⟨w,t₁,x₁,b⟩ := start_later (m := 20) c u l (by decide) high
  obtain ⟨v,x⟩ := fold_split (i := 0) (m := 5) (by decide)
    g t₁ x₁ (by rw [eq];omega)
  obtain ⟨w₃,t₃,x₃,m,y,_⟩ := follow_int (m := 2) (by decide) v x
    (by rw [eat_units,eq];omega)
  rw [eat_units,eq] at m
  rw [gain_ones,eq] at y
  rw [show s+5+2 = s+7 by omega] at t₃
  exact shortcut (m := 3) ap (by decide) (by decide) g' t₃ x₃
    (by rw [eq];omega) (by rw [eq];have := x₁ 1;omega)

theorem three_fours (c : r.c = 1) (ap : Apart owns 2)
    (u : r.Team owns (start z.toNat) 0) (l : 0 ≤ s)
    (high : 2*s+28 ≤ z) (g : Gap owns s 4) (g' : Gap owns (s+6) 4)
    (g'' : Gap owns (s+6+6) 4) : False := by
  have eq : r.base = 2 := by rw [base,c];decide
  obtain ⟨w,t₁,x₁,b⟩ := start_later (m := 28) c u l (by decide) high
  obtain ⟨v,t₂,x₂,m,y⟩ := growth ap (by decide) (by rw [eq];exact g) t₁ x₁
    (by rw [eq];omega)
  rw [eq] at t₂ m
  obtain ⟨v₃,t₃,x₃,m₃,y₃⟩ := growth ap (by decide) (by rw [eq];exact g') t₂ x₂
    (by rw [eq];omega)
  rw [eq] at t₃ m₃
  exact shortcut (m := 2) ap (by decide) (by decide) g'' t₃ x₃
    (by rw [eq];omega) (by rw [eq];have := x₁ 1;omega)

end Longest.Rules
