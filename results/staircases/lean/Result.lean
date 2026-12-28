import Count

namespace Stairs
open Finset

theorem top_square {h k : ℕ} (hh : h < k) : top (k^2+h) = 2*k-1 := by
  unfold top
  have eq : Nat.sqrt (4*(k^2+h)+1) = 2*k := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt]
      nlinarith
    · rw [Nat.le_sqrt]
      nlinarith
  rw [eq]

theorem top_product {h k : ℕ} (hh : h ≤ k) : top (k*(k+1)+h) = 2*k := by
  unfold top
  have eq : Nat.sqrt (4*(k*(k+1)+h)+1) = 2*k+1 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt]
      nlinarith
    · rw [Nat.le_sqrt]
      nlinarith
  rw [eq]
  omega

theorem iso_step {q r : ℕ} (he : top q = r) (he' : top (q+r+2) = r+2)
    (hq : q + 1 < floorCost (r+1)) : Isomorphic q (q+r+2) := by
  unfold Isomorphic Vertex
  rw [he,he']
  have ht : q < floorCost (r+1) := by omega
  refine ⟨growEquiv ht,fun x y => ?_⟩
  rw [growEquiv_val,growEquiv_val]
  have hx : Interior x.val := by unfold Interior; rwa [x.property.1,x.property.2]
  have hy := room_level ht y
  have hxy := x.property.2.trans y.property.2.symm
  have hi : Interior (grow x.val) := by
    unfold Interior
    rw [size_grow,score_grow hx.room,x.property.1,x.property.2]
    exact shift_interior ht
  rw [interior_regular hx hxy,interior_regular hi
    (by rw [score_grow hx.room,score_grow hy,hxy]),regular_grow hx.room hy hxy]

theorem all_later (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ k, m ≤ k → Isomorphic (f k) (f (k+1))) (a b : ℕ)
    (ha : m ≤ a) (hb : m ≤ b) : Isomorphic (f a) (f b) := by
  have chain (k : ℕ) (hk : m ≤ k) : Isomorphic (f m) (f k) := by
    induction hk with
    | refl => exact ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
    | @step k hk ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨g,hg⟩ := h k hk
      exact ⟨e.trans g,fun x y => (he x y).trans (hg _ _)⟩
  obtain ⟨e,he⟩ := chain a ha
  obtain ⟨g,hg⟩ := chain b hb
  refine ⟨e.symm.trans g, fun x y => ?_⟩
  have h0 := he (e.symm x) (e.symm y)
  rw [e.apply_symm_apply,e.apply_symm_apply] at h0
  exact h0.symm.trans (hg _ _)

theorem iso_square (h k l : ℕ) (hk : h+2 ≤ k) (hl : h+2 ≤ l) :
    Isomorphic (k^2+h) (l^2+h) := by
  refine all_later (fun i => i^2+h) (h+2) ?_ k l hk hl
  intro i hi
  have step : (i+1)^2+h = (i^2+h)+(2*i-1)+2 := by
    rw [show (i+1)^2 = i^2+2*i+1 by ring]
    omega
  rw [step]
  apply iso_step (top_square (by omega))
  · rw [← step, top_square (by omega)]; omega
  · rw [show 2*i-1+1=2*i by omega,floor_even]
    nlinarith

theorem iso_product (h k l : ℕ) (hk : h+1 ≤ k) (hl : h+1 ≤ l) :
    Isomorphic (k*(k+1)+h) (l*(l+1)+h) := by
  refine all_later (fun i => i*(i+1)+h) (h+1) ?_ k l hk hl
  intro i hi
  have step : (i+1)*(i+1+1)+h = (i*(i+1)+h)+2*i+2 := by ring
  rw [step]
  apply iso_step (top_product (by omega))
  · rw [← step, top_product (by omega)]; omega
  · rw [floor_odd]
    nlinarith

theorem edge_transfer {q r e : ℕ} (he : top q = r) (he' : top (q+r+2) = r+2)
    (h : q+1 = floorCost (r+1)) (hc : Nat.card (Arcs q r exceptional) = 2*e) :
    edges q = edges (q+r+2) + e := by
  unfold edges Vertex
  rw [he,he']
  exact edge_step h hc

theorem edges_square (h : ℕ) :
    edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2+h+1) := by
  have step : (h+2)^2+h = ((h+1)^2+h)+(2*h+1)+2 := by ring
  have he : top ((h+1)^2+h) = 2*h+1 := by rw [top_square (by omega)]; omega
  have he' : top (((h+1)^2+h)+(2*h+1)+2) = 2*h+1+2 := by
    rw [← step,top_square (by omega)]; omega
  have hf : (h+1)^2+h+1 = floorCost (2*h+1+1) := by
    rw [show 2*h+1+1=2*(h+1) by omega, floor_even];ring
  rw [step]
  apply edge_transfer he he' hf
  have hs : listsAll (2*h+1+1) {range (2*(h+1))} := by
    rw [show 2*h+1+1=2*(h+1) by omega]; exact lists_even _
  have hd : 2*(2*h^2+h+1) + (2*h+1+1+(2*h+1+1-2)+(2*h+1+1-2)) =
      (2*h+1+1)*(2*h+1+1) := by
    rw [show 2*h+1+1-2=2*h by omega]; ring
  rw [card_exceptional hs hf (by omega) hd, card_singleton, one_mul]

theorem edges_product (h : ℕ) (hh : 1 ≤ h) :
    edges (h*(h+1)+h) = edges ((h+1)*(h+2)+h) + (4*h^2 - 2*h + 2) := by
  have step : (h+1)*(h+2)+h = (h*(h+1)+h)+2*h+2 := by ring
  have he := top_product (h := h) (k := h) le_rfl
  have he' : top ((h*(h+1)+h)+2*h+2) = 2*h+2 := by
    rw [← step, show h+2 = h+1+1 by omega,top_product (by omega)]; omega
  have hf : h*(h+1)+h+1 = floorCost (2*h+1) := by rw [floor_odd]; ring
  rw [step]
  apply edge_transfer he he' hf
  have hn : 2*h ≤ 4*h^2 := by nlinarith
  have hd : (4*h^2-2*h+2) + (2*h+1+(2*h+1-2)+(2*h+1-2)) =
      (2*h+1)*(2*h+1) := by
    have hp := Nat.sub_add_cancel hn
    have hq : 2*h+1-2+1=2*h := by omega
    nlinarith only [hp,hq]
  rw [card_exceptional (lists_odd h) hf (by omega) hd,odd_count]

/-- All four conclusions of Conjecture 6.1. -/
theorem result :
    (∀ h k l : ℕ, h+2 ≤ k → h+2 ≤ l → Isomorphic (k^2+h) (l^2+h)) ∧
    (∀ h k l : ℕ, h+1 ≤ k → h+1 ≤ l → Isomorphic (k*(k+1)+h) (l*(l+1)+h)) ∧
    (∀ h : ℕ, edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2+h+1)) ∧
    (∀ h : ℕ, 1 ≤ h → edges (h*(h+1)+h) = edges ((h+1)*(h+2)+h) + (4*h^2-2*h+2)) :=
  ⟨iso_square,iso_product,edges_square,edges_product⟩

#print axioms result
end Stairs

