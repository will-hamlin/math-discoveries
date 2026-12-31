import Formula

namespace Six

/-! Exhaust only the local recursion, without recursion to smaller games. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def testH (a b d h : Nat) : Bool :=
  decide (8 ≤ h ∧ (21 ≤ b ∨ b+16 ≤ a+d+2*h)) ||
  ((List.range 3).all fun c => check a b c d h)

def testD (a b d : Nat) : Bool :=
  decide (3 ≤ a ∧ 3 ≤ b ∧ d+13 ≤ 2*a+b) ||
  (List.range 24).all (testH a b d)

def testB (a b : Nat) : Bool :=
  let limit := if b ≤ 2 then 2*a+b+10 else 3
  (List.range limit).all (testD a b)

def testA (a : Nat) : Bool := (List.range 33).all (testB a)

theorem part0 : testA 0 = true := by decide +kernel
theorem part1 : testA 1 = true := by decide +kernel
theorem part2 : testA 2 = true := by decide +kernel
theorem part3 : testA 3 = true := by decide +kernel
theorem part4 : testA 4 = true := by decide +kernel
theorem part5 : testA 5 = true := by decide +kernel
theorem part6 : testA 6 = true := by decide +kernel
theorem part7 : testA 7 = true := by decide +kernel
theorem part8 : testA 8 = true := by decide +kernel
theorem part9 : testA 9 = true := by decide +kernel
theorem part10 : testA 10 = true := by decide +kernel
theorem part11 : testA 11 = true := by decide +kernel

theorem box {a b c d h : Nat}
    (ha : a ≤ 11) (hb : b ≤ 32) (hc : c ≤ 2)
    (hd : d ≤ 2*a+b+9) (hh : h ≤ 23)
    (bd : b ≤ 2 ∨ d ≤ 2)
    (ab : ¬(3 ≤ a ∧ 3 ≤ b ∧ d+13 ≤ 2*a+b))
    (bh : ¬(8 ≤ h ∧ (21 ≤ b ∨ b+16 ≤ a+d+2*h))) :
    check a b c d h = true := by
  have aa : testA a = true := by
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact part0
    · exact part1
    · exact part2
    · exact part3
    · exact part4
    · exact part5
    · exact part6
    · exact part7
    · exact part8
    · exact part9
    · exact part10
    · exact part11
  have bb := List.all_eq_true.mp aa b (List.mem_range.mpr (by omega))
  unfold testB at bb
  have dd := List.all_eq_true.mp bb d (List.mem_range.mpr (by split <;> omega))
  simp only [testD, decide_eq_false ab, Bool.false_or] at dd
  have ht := List.all_eq_true.mp dd h (List.mem_range.mpr (by omega))
  simp only [testH, decide_eq_false bh, Bool.false_or] at ht
  exact List.all_eq_true.mp ht c (List.mem_range.mpr (by omega))

end Six
