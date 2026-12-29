import Library
import Short

/-! The outcome of four-row LinkStones for every positive length. -/
namespace Strip

theorem opening_extend {n x r : Nat} (hn : 0 < n)
    (h : Below (5*n) (site x r ||| near (site x r))) (k : Nat) :
    opening (n+5*k) x r = pad (opening n x r) (cap (5*n) k) := by
  have f := h.apart_cap k
  have g : 5*n ≠ 0 := by omega
  have eq : strip (n+5*k) = strip n ||| cap (5*n) k := by
    rw [strip_add,cap,if_neg g]
  apply Pos.ext <;> apply ext <;> intro i <;>
    have d := disjoint.mp f i <;>
    simp only [opening,eq,pad,hdiff,hor,hand] at * <;> grind

theorem catalog_opening {n x r : Nat} (i : Nat)
    (h : Library.get i = ⟨opening n x r,0,5*n⟩) (hn : 0 < n)
    (b : Below (5*n) (site x r ||| near (site x r))) (k : Nat) :
    ¬Wins (opening (n+5*k) x r) := by
  apply robust_loss (opening_valid _ _ _)
  have p := Catalog.at_index (catalog_ok (opening (n+5*k) x r).size) i
  rw [h] at p
  change Lift _ (5*n) (opening n x r) 0 at p
  have v := p k 0
  simpa only [shift,Nat.shiftLeft_zero,← opening_extend hn b] using v

theorem frozen {x : Pos} (hx : x.Valid) (i : Nat)
    (h : Library.get i = ⟨x,0,0⟩) : ¬Wins x := by
  apply lift_loss hx
  have p := Catalog.at_index (catalog_ok x.size) i
  rw [h] at p
  exact p

theorem defense {n x r : Nat} (m i : Nat)
    (hm : m ≠ 0 ∧ sub m (opening n x r).b)
    (h : Library.get i = ⟨play (opening n x r) m,0,0⟩) : Wins (opening n x r) :=
  wins_reply (opening_valid _ _ _) (m := m) hm (frozen (play_valid (opening_valid _ _ _) m) i h)

/-- An explicit winning reply to an opening, in every extension. -/
theorem defense_more {n x r : Nat} (m i : Nat)
    (hm : m ≠ 0 ∧ sub m (opening n x r).b)
    (h : Library.get i = ⟨play (opening n x r) m,0,5*n⟩) (hn : 0 < n)
    (o : Below (5*n) (site x r ||| near (site x r))) (b : Away (5*n) m) (k : Nat) :
    Wins (opening (n+5*k) x r) := by
  have good := opening_valid (n+5*k) x r
  rw [opening_extend hn o] at good ⊢
  apply wins_reply good (m := m) hm
  apply robust_loss (play_valid good m)
  rw [pad_play (b.boundary k)]
  have p := Catalog.at_index (catalog_ok (pad (play (opening n x r) m) (cap (5*n) k)).size) i
  rw [h] at p
  change Lift _ (5*n) _ 0 at p
  simpa only [shift,Nat.shiftLeft_zero] using p k 0

/-- A is the second square in the first row. B is the fourth square in
the second row. In a losing case for the opener, give a winning reply. -/
theorem A3 : ¬Wins (opening 3 1 0) :=
  frozen (opening_valid _ _ _) 0 (by rfl)
theorem A4 (k : Nat) : ¬Wins (opening (4+5*k) 1 0) :=
  catalog_opening 163 (by rfl) (by decide) (by decide) k
theorem A5 (k : Nat) : ¬Wins (opening (5+5*k) 1 0) :=
  catalog_opening 167 (by rfl) (by decide) (by decide) k
theorem A6 (k : Nat) : Wins (opening (6+5*k) 1 0) :=
  defense_more 1025 213 (by decide) (by rfl) (by decide) (by decide) (by decide) k
theorem A7 (k : Nat) : Wins (opening (7+5*k) 1 0) :=
  defense_more 1 214 (by decide) (by rfl) (by decide) (by decide) (by decide) k
theorem A8 (k : Nat) : ¬Wins (opening (8+5*k) 1 0) :=
  catalog_opening 3 (by rfl) (by decide) (by decide) k

theorem B4 : ¬Wins (opening 4 3 1) :=
  frozen (opening_valid _ _ _) 171 (by rfl)
theorem B5 : Wins (opening 5 3 1) :=
  defense 131072 229 (by decide) (by rfl)
theorem B6 (k : Nat) : ¬Wins (opening (6+5*k) 3 1) :=
  catalog_opening 170 (by rfl) (by decide) (by decide) k
theorem B7 (k : Nat) : ¬Wins (opening (7+5*k) 3 1) :=
  catalog_opening 197 (by rfl) (by decide) (by decide) k
theorem B8 (k : Nat) : Wins (opening (8+5*k) 3 1) :=
  defense_more 2097152 230 (by decide) (by rfl) (by decide) (by decide) (by decide) k
theorem B9 (k : Nat) : ¬Wins (opening (9+5*k) 3 1) :=
  catalog_opening 235 (by rfl) (by decide) (by decide) k
theorem B10 (k : Nat) : Wins (opening (10+5*k) 3 1) :=
  defense_more 131072 238 (by decide) (by rfl) (by decide) (by decide) (by decide) k

theorem second_top (n : Nat) (h : 3 ≤ n) :
    ¬Wins (opening n 1 0) ↔ n%5 = 0 ∨ n%5 = 3 ∨ n%5 = 4 := by
  by_cases t : n = 3
  · exact t.symm ▸ (show ¬Wins (opening 3 1 0) ↔ 3%5 = 0 ∨ 3%5 = 3 ∨ 3%5 = 4 from
      iff_of_true A3 (by decide))
  let k := (n-4)/5
  have g : n = 4+5*k ∨ n = 5+5*k ∨ n = 6+5*k ∨ n = 7+5*k ∨ n = 8+5*k := by
    dsimp only [k]
    omega
  rcases g with a|a|a|a|a <;> rw [a]
  · exact iff_of_true (A4 k) (by omega)
  · exact iff_of_true (A5 k) (by omega)
  · exact iff_of_false (fun q => q (A6 k)) (by omega)
  · exact iff_of_false (fun q => q (A7 k)) (by omega)
  · exact iff_of_true (A8 k) (by omega)

theorem fourth_inner (n : Nat) (h : 4 ≤ n) :
    ¬Wins (opening n 3 1) ↔ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 4 := by
  by_cases s : n = 4
  · subst n
    exact iff_of_true B4 (by decide)
  by_cases t : n = 5
  · subst n
    exact iff_of_false (fun q => q B5) (by decide)
  let k := (n-6)/5
  have g : n = 6+5*k ∨ n = 7+5*k ∨ n = 8+5*k ∨ n = 9+5*k ∨ n = 10+5*k := by
    dsimp only [k]
    omega
  rcases g with a|a|a|a|a <;> rw [a]
  · exact iff_of_true (B6 k) (by omega)
  · exact iff_of_true (B7 k) (by omega)
  · exact iff_of_false (fun q => q (B8 k)) (by omega)
  · exact iff_of_true (B9 k) (by omega)
  · exact iff_of_false (fun q => q (B10 k)) (by omega)

theorem long_board (n : Nat) (h : 3 ≤ n) : FirstWins n := by
  by_cases a : n%5 = 0 ∨ n%5 = 3 ∨ n%5 = 4
  · exact ⟨1,by omega,0,by decide,(second_top n h).mpr a⟩
  · have h4 : 4 ≤ n := by omega
    exact ⟨3,by omega,1,by decide,(fourth_inner n h4).mpr (by omega)⟩

/-- First player wins on 4 by n exactly when n is at least three. -/
theorem four_rows : ∀ n : Nat, 0 < n → (FirstWins n ↔ 3 ≤ n) := by
  intro n hn
  refine ⟨?_,long_board n⟩
  intro h
  have a : n ≠ 1 := by rintro rfl; exact one_column h
  have b : n ≠ 2 := by rintro rfl; exact two_columns h
  omega

end Strip

#print axioms Strip.four_rows
