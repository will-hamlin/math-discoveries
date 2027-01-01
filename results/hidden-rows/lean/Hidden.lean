import Corners

/-! A single opening row works before either short length is revealed. The square can be chosen after revealing only the middle length. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {p q r a t : ℕ}

def TopCut (p a x : ℕ) : Prop :=
  0 < x ∧ x < p ∧ ∀ q r, a ≤ r → r ≤ q → q ≤ p →
    Losing x (min q x) (min r x)

def MiddleCut (p a x : ℕ) : Prop :=
  ∀ q r, a ≤ r → r ≤ q → q ≤ p → x < q ∧ Losing p x (min r x)

def BottomCut (p a : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ q r, a ≤ r → r ≤ q → q ≤ p → b q < r ∧ Losing p q (b q)

def Plan (p a : ℕ) : Prop :=
  (∃ x, MiddleCut p a x) ∨ (∃ b, BottomCut p a b)

def Sealed (p a : ℕ) : Prop :=
  (∃ x, TopCut p a x) ∨ (∃ x, MiddleCut p a x) ∨ (∃ x, BottomCut p a (fun _ => x))

def Threshold (p t : ℕ) : Prop := D t = p ∨ Start p t

theorem threshold_exists (hp : 0 < p) : ∃ t, Threshold p t := by
  rcases openings hp with ⟨s,h⟩ | ⟨s,h⟩
  · exact ⟨s,.inr h⟩
  exact ⟨s,.inl h⟩

theorem threshold_info (h : Threshold p t) :
    t < p ∧ p+1579 ≤ 1663*(p-t) ∧ ∃ q, t ≤ q ∧ q ≤ p ∧ Losing p q t := by
  rcases h with e | b
  · have := diagonal_gt t
    have := diagonal_gap t
    exact ⟨by omega,by omega,t,le_rfl,by omega,board le_rfl (by omega) e⟩
  · have := b.1
    have := start_gap b
    exact ⟨by omega,by omega,p,by omega,le_rfl,board (by omega) le_rfl b.2⟩

theorem plan_wins (h : Plan p a) (ar : a ≤ r) (rq : r ≤ q) (qp : q ≤ p) :
    ¬Losing p q r := by
  intro bad
  rcases h with ⟨x,w⟩ | ⟨b,w⟩
  · obtain ⟨u,z⟩ := w q r ar rq qp
    exact second bad u z
  · obtain ⟨u,z⟩ := w q r ar rq qp
    exact third bad u z

theorem same_middle (e : D t = p) (l : t < a) : MiddleCut p a t := by
  intro q r ar rq qp
  rw [Nat.min_eq_right (show t ≤ r by omega)]
  exact ⟨by omega,board le_rfl (by omega) e⟩

theorem same_bottom (s : Start p t) (l : t < a) : ∃ b, BottomCut p a b := by
  have choices : ∀ q, ∃ x, a ≤ q → q ≤ p → x ≤ t ∧ f q x = p := by
    intro q
    by_cases h : a ≤ q ∧ q ≤ p
    · by_cases e : q = p
      · subst q
        exact ⟨t,fun _ _ => ⟨le_rfl,s.2⟩⟩
      obtain ⟨x,xt,b⟩ := propagation s (show t ≤ q by omega) (show q < p by omega)
      exact ⟨x,fun _ _ => ⟨xt.le,b⟩⟩
    · exact ⟨0,fun g k => False.elim (h ⟨g,k⟩)⟩
  refine ⟨fun q => Classical.choose (choices q),?_⟩
  intro q r ar rq qp
  obtain ⟨u,e⟩ := Classical.choose_spec (choices q) (ar.trans rq) qp
  have v := lt_of_le_of_lt u (l.trans_le ar)
  exact ⟨v,board (v.le.trans rq) qp e⟩

theorem exact_threshold (h : Threshold p t) : Plan p a ↔ t < a := by
  constructor
  · intro w
    obtain ⟨_,_,q,tq,qp,b⟩ := threshold_info h
    by_contra bad
    exact plan_wins w (by omega : a ≤ t) tq qp b
  · intro l
    rcases h with e | s
    · exact .inl ⟨t,same_middle e l⟩
    exact .inr (same_bottom s l)

/-- A uniform decision rule for the partially hidden position. -/
theorem hidden (hp : 0 < p) (h : 1662*p < 1663*a + 1579) : Plan p a := by
  obtain ⟨t,u⟩ := threshold_exists hp
  have ⟨lt,bd,_⟩ := threshold_info u
  exact (exact_threshold u).mpr (by omega)

/-- Fix the top length. Every admissible middle length needs a different
square for a uniform bottom-row opening. -/
theorem different_squares {b : ℕ → ℕ} (w : BottomCut p a b) {i j : ℕ}
    (ai : a ≤ i) (ij : i < j) (jp : j ≤ p) : b i ≠ b j := by
  intro e
  obtain ⟨u,fst⟩ := w i i ai le_rfl (by omega)
  obtain ⟨v,snd⟩ := w j j (by omega) le_rfl jp
  rw [← e] at v snd
  have pi : 0 < p := by omega
  exact row_distinct u.le ij jp ((losing_iff pi jp v.le).mp snd)
    ((losing_iff pi (by omega) u.le).mp fst)

/-- When at least two middle lengths are possible, one fixed square
works exactly in the case of a middle-row opening within the winning range. -/
theorem sealed_iff (ap : a < p) (h : Threshold p t) :
    Sealed p a ↔ D t = p ∧ t < a := by
  constructor
  · rintro (⟨x,v,z,u⟩ | ⟨x,u⟩ | ⟨x,u⟩)
    · have b := u p p ap.le le_rfl le_rfl
      rw [Nat.min_eq_right z.le] at b
      exact False.elim (rectangle v b)
    · have l := (exact_threshold h).mp (show Plan p a from .inl ⟨x,u⟩)
      obtain ⟨xp,b⟩ := u p p ap.le le_rfl le_rfl
      rw [Nat.min_eq_right xp.le] at b
      have e : D x = p := (losing_iff (by omega) xp.le le_rfl).mp b
      rcases h with d | s
      · exact ⟨d,l⟩
      exact False.elim (exclusive ⟨t,s⟩ ⟨x,e⟩)
    · exact False.elim (different_squares u (le_refl a) ap le_rfl rfl)
  · rintro ⟨d,l⟩
    exact .inr (.inl ⟨t,same_middle d l⟩)

end
end Chomp.Scale
