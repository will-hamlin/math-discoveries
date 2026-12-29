import FourRows

/-! Why two fixed choices are necessary. The only winning squares on
length three are the two outer squares of the middle column. Both fail
on length six. -/
namespace Strip

theorem length_three {x r : Nat} (hx : x < 3) (hr : r < 4) :
    ¬Wins (opening 3 x r) ↔ x = 1 ∧ (r = 0 ∨ r = 3) := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact iff_of_false (fun h => h (defense 2 71 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 1 71 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 8 30 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 4 30 (by decide) (by rfl))) (by decide)
  · exact iff_of_true A3 (by decide)
  · exact iff_of_false (fun h => h (defense 128 228 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 64 228 (by decide) (by rfl))) (by decide)
  · exact iff_of_true (frozen (opening_valid _ _ _) 226 (by rfl)) (by decide)
  · exact iff_of_false (fun h => h (defense 2048 179 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 1024 179 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 8192 227 (by decide) (by rfl))) (by decide)
  · exact iff_of_false (fun h => h (defense 4096 227 (by decide) (by rfl))) (by decide)

theorem no_single_square :
    ¬∃ x r : Nat, ∀ n : Nat, 3 ≤ n → x < n ∧ r < 4 ∧ ¬Wins (opening n x r) := by
  rintro ⟨x,r,h⟩
  obtain ⟨hx,hr,win⟩ := h 3 (by decide)
  obtain ⟨rfl,rfl|rfl⟩ := (length_three hx hr).mp win
  · exact (h 6 (by decide)).2.2 (A6 0)
  · exact (h 6 (by decide)).2.2 (defense 8200 220 (by decide) (by rfl))

end Strip
