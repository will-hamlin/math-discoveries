import Scanner
import OpenWord

/-! Every opening on the four-row strip. The five-column cycles follow
from the machine. The only finite comparisons use the 20 combinations of
row and leading residue, with five possible trailing residues. -/
namespace Strip.Scan
set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def firstState (x r : Nat) := FourScan.go (drift FourScan 0 x) (2^r)

theorem table_cycles : ∀ x : Fin 5, ∀ r : Fin 4,
    drift FourScan (firstState x r) 6 = drift FourScan (firstState x r) 1 ∧
    FourScan.fin (drift FourScan (firstState x r) 5) = FourScan.fin (firstState x r) := by
  decide

theorem table_small : ∀ x : Fin 5, ∀ r : Fin 4, ∀ y : Fin 5,
    FourScan.fin (drift FourScan (firstState x r) y) =
      rule ((x.val+1+y.val)%5) ((x.val+1)%5) r := by
  decide

theorem opening_value (x r y : Nat) (hr : r < 4) :
    FourScan.fin (FourScan.read 0 (single x r y)) =
      rule ((x+1+y)%5) ((x+1)%5) r := by
  have a := table_cycles ⟨x%5,by omega⟩ ⟨r,hr⟩
  have b := table_small ⟨x%5,by omega⟩ ⟨r,hr⟩ ⟨y%5,by omega⟩
  rw [read_single,cycle_start FourScan (by rfl)]
  change FourScan.fin (drift FourScan (firstState (x%5) r) y) = _
  rw [cycle_end FourScan _ a.1 a.2]
  change FourScan.fin (drift FourScan (firstState (x%5) r) (y%5)) =
    rule ((x%5+1+y%5)%5) ((x%5+1)%5) r at b
  rw [b,show (x%5+1+y%5)%5 = (x+1+y)%5 by omega,show (x%5+1)%5 = (x+1)%5 by omega]

theorem all_openings : AllOpenings := by
  intro n x r hx hr
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hx)
  have t := every_position (single_along x r y hr)
  rwa [single_pos,opening_value x r y hr] at t

#print axioms every_position
#print axioms all_openings

end Strip.Scan
