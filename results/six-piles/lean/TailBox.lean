import Tail
namespace Six.Tail
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def test (a : Nat) : Bool :=
  (List.range 21).all fun b =>
    (List.range (if b ≤ 4 then 2*a+b+4 else 5)).all fun d =>
      (List.range 14).all fun h =>
        (List.range 4).all fun c => ok a b c d h

theorem row0 : test 0 = true := by decide +kernel
theorem row1 : test 1 = true := by decide +kernel
theorem row2 : test 2 = true := by decide +kernel
theorem row3 : test 3 = true := by decide +kernel
theorem row4 : test 4 = true := by decide +kernel
theorem row5 : test 5 = true := by decide +kernel
theorem row6 : test 6 = true := by decide +kernel
theorem row7 : test 7 = true := by decide +kernel

theorem row8 : test 8 = true := by decide +kernel

theorem box {a b c d h : Nat} (small : a ≤ 8) (front : b ≤ 20) (mid : c ≤ 3)
    (back : d ≤ 2*a+b+3) (thin : b ≤ 4 ∨ d ≤ 4) (top : h ≤ 13) :
    ok a b c d h = true := by
  have aa : test a = true := by
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
  have bb := List.all_eq_true.mp aa b (List.mem_range.mpr (by omega))
  have dd := List.all_eq_true.mp bb d (List.mem_range.mpr (by split <;> omega))
  have hh := List.all_eq_true.mp dd h (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp hh c (List.mem_range.mpr (by omega))

end Six.Tail
