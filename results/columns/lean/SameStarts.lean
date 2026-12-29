import PentagonRule
import Line2Rule

/-! Five sites in a ring and two sites joined by an edge give exactly
the same winning columns. They can have different games after the start. -/
namespace Chain
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Distances are measured in columns, not cells on the ring. -/
def goodColumn (x y : Nat) : Prop :=
  x % 3 ≠ 2 ∧ y % 3 ≠ 2 ∧ (x % 3 = 1 ∨ y % 3 = 1)

instance (x y : Nat) : Decidable (goodColumn x y) := by unfold goodColumn; infer_instance

theorem pentagon_starts (x r y : Nat) (hr : r < 5) :
    Losing Pentagon.graph (single x r y) ↔ goodColumn x y := by
  have tab : ∀ i : Fin 7, ∀ j : Fin 7, ∀ z : Fin 5,
      PentagonScan.fin (PentagonScan.read 0 (single i z j)) = true ↔
        goodColumn i j := by decide
  have eq (n : Nat) : clip 1 6 n % 3 = n % 3 := by unfold clip; split <;> omega
  have hs := tab ⟨_,clip_lt 1 x (by decide : 0 < 6)⟩
    ⟨_,clip_lt 1 y (by decide : 0 < 6)⟩ ⟨r,hr⟩
  change PentagonScan.fin (PentagonScan.read 0 (single (clip 1 6 x) r (clip 1 6 y))) = true ↔
    goodColumn (clip 1 6 x) (clip 1 6 y) at hs
  rw [Pentagon.starts_map x r y hr,hs]
  simp only [goodColumn,eq]

theorem two_starts (x r y : Nat) (hr : r < 2) :
    Losing Line2.graph (single x r y) ↔ goodColumn x y := by
  have tab : ∀ i : Fin 4, ∀ j : Fin 4, ∀ z : Fin 2,
      Line2Scan.fin (Line2Scan.read 0 (single i z j)) = true ↔
        goodColumn i j := by decide
  have eq (n : Nat) : clip 1 3 n % 3 = n % 3 := by unfold clip; split <;> omega
  have hs := tab ⟨_,clip_lt 1 x (by decide : 0 < 3)⟩
    ⟨_,clip_lt 1 y (by decide : 0 < 3)⟩ ⟨r,hr⟩
  change Line2Scan.fin (Line2Scan.read 0 (single (clip 1 3 x) r (clip 1 3 y))) = true ↔
    goodColumn (clip 1 3 x) (clip 1 3 y) at hs
  rw [Line2.starts_map x r y hr,hs]
  simp only [goodColumn,eq]

theorem same_starts (x r s y : Nat) (hr : r < 5) (hs : s < 2) :
    Losing Pentagon.graph (single x r y) ↔ Losing Line2.graph (single x s y) :=
  (pentagon_starts _ _ _ hr).trans (two_starts _ _ _ hs).symm

#print axioms same_starts
#print axioms pentagon_starts

end Chain
