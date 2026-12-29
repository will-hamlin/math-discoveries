import Least
import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl

/-! Long periods are checked in small blocks to limit the kernel's
recursion depth. An elaborator supplies intermediate values. Each
block has to prove its output by reflexivity from the preceding output.
The conclusion is the same equality used for the smaller direct tests. -/
namespace Rings.Packed

abbrev Trace := Reg × Nat

def chunk (m i : Nat) (q : Trace) : Nat → Trace
  | 0 => q
  | k+1 =>
    let r := chunk m i q k
    (update m r.1,r.2 ||| (if flash m r.1 then 2^(i+k) else 0))

theorem chunk_spec (m i k : Nat) : record m (i+k) = chunk m i (record m i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,record,chunk,← ih]
    rfl

theorem first_line (m : Nat) : record m 0 = (startReg m,0) := rfl

theorem follow (m i k : Nat) (q r : Trace)
    (prior : record m i = q) (next : chunk m i q k = r) : record m (i+k) = r := by
  rw [chunk_spec,prior,next]

theorem close (m p w : Nat) (h : record m p = (startReg m,w)) (pos : 0 < p)
    (b : openingBit m (nonzero m) = w.testBit (p-1)) : check m p w = true := by
  simp [check,h,pos,b]

theorem at_one_false {m : Nat} (hm : 1 < m) :
    openingBit m (nonzero m) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,hp⟩ := (first_iff (by decide : 0 < 1)).mp ((atOne m).mp h)
  have e := (empty_gap (by omega : 0 < m) True (seedPair i)).mp hp
  have t := congrArg (fun p : Tip m => Rooms.number p.1) e
  change Rooms.number (fun j => j=i) = Rooms.number (fun _ : Fin m => True) at t
  rw [Rooms.singleton_count,Rooms.all_count] at t
  omega

open Lean Elab Command

private def saveLine (name : Name) (ty proof : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl {name,levelParams := [],type := ty,value := proof}

private def traceEq (x y : Expr) :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Trace) x y

private def byRefl (x : Expr) :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Trace) x

elab "#trace_ring " m:num p:num b:num " as " ident:ident : command => do
  let width := m.getNat
  let period := p.getNat
  let batch := b.getNat
  if batch == 0 || period == 0 then throwError "Use a positive block size and period"
  let root := ident.getId
  let w := mkRawNatLit width
  let mut r : Trace := (startReg width,0)
  let mut prior := mkApp (mkConst ``first_line) w
  let mut i := 0
  for _ in [:period] do
    if i == period then break
    let count := min batch (period-i)
    let s := chunk width i r count
    let q := toExpr r
    let next := toExpr s
    let proof := mkApp7 (mkConst ``follow) w (mkRawNatLit i) (mkRawNatLit count)
      q next prior (byRefl next)
    i := i+count
    let nm := if i == period then root else Name.str root s!"at{i}"
    let ty := traceEq (mkApp2 (mkConst ``record) w (mkRawNatLit i)) next
    saveLine nm ty proof
    prior := mkConst nm
    r := s
    if i == period || (i / batch) % 10 == 0 then
      IO.println s!"Checked {i} of {period} steps for capacity {width}"
      (← IO.getStdout).flush

end Rings.Packed
