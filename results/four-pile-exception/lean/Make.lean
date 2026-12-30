import Lean
import Grid

/-! Generate data only. The checker uses the literal planes produced
here, with no trust in the calculation that produced them. -/
namespace PileCodes
open Lean Elab Term

private def fast (s : Nat) : Nat :=
  let a := s <<< 1
  let b := a ||| ((s ||| a) <<< 25)
  let c := b ||| ((s ||| b) <<< 1450)
  c ||| ((s ||| c) <<< 100050)

private def settle (r q : Nat) : Nat → Nat
  | 0 => q
  | k+1 =>
    let p := r ^^^ (r &&& fast q)
    if p=q then p else settle r p k

private def layers (r : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let s := settle r 0 244
    s :: layers (r ^^^ s) n

elab "fourPileData" : term => do
  let ty := Lean.mkConst ``Nat
  let mut e := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in (layers grid 16).reverse do
    e := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty (mkNatLit v) e
  return e

end PileCodes
