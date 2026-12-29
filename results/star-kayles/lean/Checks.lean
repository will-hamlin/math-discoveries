import Data
import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl

/-! Check short consecutive blocks to keep the kernel's memory use low.
Each proof extends the checked prefix by direct reduction of the next
block. The metaprogram provides only natural numbers and proof terms. -/
namespace StarKayles

theorem join_run (s i k : Nat) (a : run value s 1 i = true)
    (b : run value s (1+i) k = true) : run value s 1 (i+k) = true := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [run,Bool.and_eq_true] at b
    rw [←Nat.add_assoc,run,Bool.and_eq_true,←Nat.add_assoc]
    exact ⟨ih b.1,b.2⟩

theorem empty_run (s : Nat) : run value s 1 0 = true := rfl

open Lean Elab Command

elab "#check_row " s:num " through " n:num " as " name:ident : command => do
  let root := name.getId
  let y := mkRawNatLit s.getNat
  let limit := n.getNat
  if limit == 0 then throwError "Use a positive limit"
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut i := 0
  let mut prior := mkApp (mkConst ``empty_run) y
  for _ in [:limit] do
    if i == limit then break
    let count := min 16 (limit-i)
    let proof := mkApp5 (mkConst ``join_run) y (mkRawNatLit i) (mkRawNatLit count) prior yes
    i := i+count
    let label := if i == limit then root else Name.str root s!"to{i}"
    let fn := mkApp4 (mkConst ``run) (mkConst ``value) y (mkRawNatLit 1) (mkRawNatLit i)
    let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) fn (mkConst ``Bool.true)
    liftCoreM <| addDecl <| .thmDecl {
      name := label,levelParams := [],type := ty,value := proof}
    prior := mkConst label
  IO.println s!"Checked {root} through {i}"
  (← IO.getStdout).flush

end StarKayles
