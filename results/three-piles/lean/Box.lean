import Formula

/-! 3,654 sorted triples. Only the local mex equation is needed. -/
namespace ThreePiles

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096

def slice (c : Nat) :=
  (List.range (c+1)).all fun b =>
    (List.range (b+1)).all fun a => check a b c

def verified : Bool := (List.range 27).all slice

theorem base_ok : verified = true := by decide +kernel

theorem box {a b c : Nat} (ab : a≤b) (bc : b≤c) (bound : c≤26) :
    check a b c = true := by
  have cc := List.all_eq_true.mp base_ok c (List.mem_range.mpr (by omega))
  have bb := List.all_eq_true.mp cc b (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp bb a (List.mem_range.mpr (by omega))

end ThreePiles
