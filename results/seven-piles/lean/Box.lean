import Shape

namespace Seven
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def test (a : Nat) : Bool :=
  (List.range 4).all fun b =>
    (List.range 4).all fun c =>
      (List.range 4).all fun d =>
        (List.range 4).all fun e => check ⟨a,b,c,d,e⟩

theorem base0 : test 0 = true := by decide +kernel
theorem base1 : test 1 = true := by decide +kernel
theorem base2 : test 2 = true := by decide +kernel
theorem base3 : test 3 = true := by decide +kernel

theorem box {a b c d e : Nat} (ha : a≤3) (hb : b≤3) (hc : c≤3) (hd : d≤3) (he : e≤3) :
    check ⟨a,b,c,d,e⟩ = true := by
  have t : test a = true := by
    have q : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases q with rfl|rfl|rfl|rfl
    · exact base0
    · exact base1
    · exact base2
    · exact base3
  have x := List.all_eq_true.mp t b (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp x c (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp y d (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp z e (List.mem_range.mpr (by omega))

end Seven
