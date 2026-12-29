import Catalog
import Sixteen

/-! Eight is the largest possible blank-board value with at most three neighbors. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxRecDepth 65536

theorem pattern : Pattern tree := by unfold Pattern; decide +kernel
theorem listing : catalog book 16 8 := by unfold catalog; decide +kernel
theorem maximum : Tree (board tree) ∧ Bounded (board tree) 3 ∧ (board tree).value=8 :=
  ⟨(shape pattern).1,(shape pattern).2,realized accepted listing⟩

def openingList : List Nat := [5,1,4,0,0,6,0,0,2,0,3,2,7,1,1,1]

theorem all_openings (i : Fin 16) :
    (board tree).score (single i)=openingList[i.val]'(by change _<16; omega) := by
  rw [start accepted i (listing.1 i).1]
  exact (by decide +kernel : ∀ j : Fin 16,
    find book (2^j.val)-1=openingList[j.val]'(by change _<16; omega)) i

theorem only_seven (i : Fin 16) : (board tree).score (single i)=7 ↔ i.val=12 := by
  rw [all_openings]
  exact (by decide +kernel : ∀ j : Fin 16,
    openingList[j.val]'(by change _<16; omega)=7 ↔ j.val=12) i

theorem sharp : Achieves 8 := done pattern accepted listing

end
end StoneValues.Thin
