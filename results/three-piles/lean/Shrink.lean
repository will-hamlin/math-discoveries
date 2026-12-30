import Formula

/-! Five local symmetries suffice to check arbitrary pile sizes. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

/-- Each translation preserves the seven candidates and the position itself. -/
def Near (a b c x y z : Nat) :=
  ∀ p q r, p≤1 → q≤1 → r≤1 → entry a b c p q r = entry x y z p q r

theorem carry (ab : a≤b) (bc : b≤c) (xy : x≤y) (yz : y≤z)
    (h : Near a b c x y z) : check a b c=check x y z := by
  have w := h 0 0 0 (by decide) (by decide) (by decide)
  simp [entry,allowed,ab,bc,xy,yz] at w
  have m : options a b c=options x y z := by
    apply List.map_congr_left
    rintro ⟨p,q,r⟩ t
    simp [shifts] at t
    exact h _ _ _ (by omega) (by omega) (by omega)
  simp only [check,m,w]

theorem long (ab : a≤b) (cut : a+b+2≤c) : Near a b (c+2) a b c := by
  intro p q r hp hq hr
  unfold entry
  split <;> split <;> unfold allowed at *
  · unfold value
    congr 1 <;> omega
  · omega
  · omega
  · rfl

theorem last_gap (ab : a≤b) (cut : 4≤a) (gap : b+2≤c) :
    Near (a+2) (b+2) (c+4) a b c := by
  intro p q r hp hq hr
  unfold entry
  split <;> split <;> unfold allowed at *
  · unfold value
    congr 1 <;> omega
  · omega
  · omega
  · rfl

theorem first_gap (bc : b≤c) (cut : 3*a+3≤b+c) (gap : a+2≤b) :
    Near a (b+2) (c+2) a b c := by
  intro p q r hp hq hr
  unfold entry
  split <;> split <;> unfold allowed at *
  · unfold value
    congr 1 <;> omega
  · omega
  · omega
  · rfl

theorem together (ab : a≤b) (bc : b≤c) (cut : b+c+8≤3*a) :
    Near (a+4) (b+4) (c+4) a b c := by
  intro p q r hp hq hr
  unfold entry
  split <;> split <;> unfold allowed at *
  · unfold value
    congr 1 <;> omega
  · omega
  · omega
  · rfl

theorem inside (bc : b≤c) (gap : a+2≤b) (cut : c+5≤a+b) :
    Near (a+4) (b+6) (c+6) a b c := by
  intro p q r hp hq hr
  unfold entry
  split <;> split <;> unfold allowed at *
  · unfold value
    congr 1 <;> omega
  · omega
  · omega
  · rfl

end ThreePiles
