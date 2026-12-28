import Common
open Stairs

/-- F. B. Lyudogovskiy, arXiv:2612.35794v1, Conjecture 6.1 (page 6).
    The differences are written as equalities with addition, so that
    truncated subtraction on naturals cannot obscure their direction. -/
def Conjecture61 : Prop :=
  (∀ h k l : ℕ, h + 2 ≤ k → h + 2 ≤ l → Isomorphic (k^2 + h) (l^2 + h)) ∧
  (∀ h k l : ℕ, h + 1 ≤ k → h + 1 ≤ l → Isomorphic (k*(k+1) + h) (l*(l+1) + h)) ∧
  (∀ h : ℕ, edges ((h+1)^2 + h) = edges ((h+2)^2 + h) + (2*h^2 + h + 1)) ∧
  (∀ h : ℕ, 1 ≤ h →
    edges (h*(h+1) + h) = edges ((h+1)*(h+2) + h) + (4*h^2 - 2*h + 2))

