import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Verify

/-! Read ordinary decimal integers and submit a proof for each tile to
the kernel. The parser is outside the trusted mathematical argument.
The public theorem independently specifies the actual game and openings. -/
open Lean Elab Command Strip
namespace StripReplay

private def refl (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x
private def trueProof := refl (mkConst ``Bool) (mkConst ``Bool.true)
private def num := mkRawNatLit
private def pair (w b : Nat) := mkApp2 (mkConst ``Pos.mk) (num w) (num b)

private partial def recipe (d : Array Nat) (i : Nat) : Expr × Nat :=
  match d[i]! with
  | 0 => (mkConst ``Recipe.stop,i+1)
  | 1 => (mkApp3 (mkConst ``Recipe.ref) (num d[i+1]!) (num d[i+2]!) (num d[i+3]!),i+4)
  | 2 =>
    let (q,j) := recipe d (i+1)
    (mkApp (mkConst ``Recipe.trim) q,j)
  | 3 =>
    let (q,j) := recipe d (i+3)
    (mkApp3 (mkConst ``Recipe.leaf) (num d[i+1]!) (num d[i+2]!) q,j)
  | k =>
    let (p,j) := recipe d (i+3)
    let (q,h) := recipe d j
    (mkApp4 (mkConst ``Recipe.cut) (toExpr (k == 5)) (pair d[i+1]! d[i+2]!) p q,h)

private def plans (d : Array Nat) (i : Nat) : List Nat → Expr × Nat
  | [] =>
    let r := d[i]!
    let (p,j) := if r == 0 then (mkConst ``Recipe.stop,i+1) else recipe d (i+1)
    (mkApp2 (mkConst ``Plan.result) (num r) p,j)
  | b::bs =>
    let (l,j) := plans d i bs
    let (r,k) := plans d j bs
    (mkApp3 (mkConst ``Plan.test) (num b) l r,k)

private def parseLine (s : String) : Array Nat :=
  ((s.trimAscii.toString.splitOn " ").map (·.toNat!)).toArray

private def parsePlan (line : String) : CommandElabM Expr := do
  let d := parseLine line
  let n := d[0]!
  if n > 16 || d.size < n+2 then throwError "Invalid number of mask bits"
  let (t,used) := plans d (1+n) (d.extract 1 (1+n)).toList
  if used != d.size then throwError "Unexpected plan length"
  return t

private def rowName (root : Name) (i : Nat) := Name.str root ("row" ++ toString i)

private partial def tree (c : Expr) (root : Name) (rows : Array Expr)
    (pos stride count : Nat) : Expr × Expr :=
  if count ≤ 1 then
    (mkApp (mkConst ``Catalog.leaf) rows[pos]!, mkConst (rowName root pos))
  else
    let (l,p) := tree c root rows pos (2*stride) ((count+1)/2)
    let (r,q) := tree c root rows (pos+stride) (2*stride) (count/2)
    (mkApp2 (mkConst ``Catalog.fork) l r,mkApp5 (mkConst ``steps_both) c l r p q)

private def submit (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name := name,levelParams := [],type := ty,value := val }

elab "#verify_strip " path:str " as " label:ident : command => do
  let root := label.getId
  let lines := ((← IO.FS.readFile path.getString).trimAscii.toString.splitOn "\n").toArray
  let n := lines[0]!.trimAscii.toString.toNat!
  if n < 1 || lines.size < 2*n+1 then throwError "Incomplete catalog"
  let mut rows := #[]
  let mut sizes := #[]
  for i in [1:n+1] do
    let d := parseLine lines[i]!
    if d.size != 5 || (d[4]! != 1 && d[4]! != 2) then throwError "Invalid tile {i}"
    rows := rows.push (mkApp3 (mkConst ``Tile.mk) (pair d[0]! d[1]!) (num d[2]!) (num d[3]!))
    sizes := sizes.push d[4]!
  let c := mkConst root
  let (cat,pr) := tree c root rows 0 1 n
  liftCoreM <| addDecl <| .defnDecl {
    name := root,levelParams := []
    type := mkConst ``Catalog,value := cat,hints := .abbrev,safety := .safe }
  let mut j := 1+n
  for i in [:n] do
    let t := rows[i]!
    let p ← parsePlan lines[j]!
    let mut h := mkApp4 (mkConst ``next_one) c t p trueProof
    j := j+1
    if sizes[i]! == 2 then
      let q ← parsePlan lines[j]!
      j := j+1
      h := mkApp6 (mkConst ``next_two) c t p q trueProof trueProof
    let eq := refl (mkConst ``Tile) t
    let pf := mkApp5 (mkConst ``row_step) c (num i) t eq h
    submit (rowName root i) (mkApp2 (mkConst ``Steps) c (mkApp (mkConst ``Catalog.leaf) t)) pf
    if (i+1) % 10 == 0 || i+1 == n then
      IO.println s!"Kernel checked {i+1} of {n} strip templates"
      (← IO.getStdout).flush
  if j != lines.size then throwError "Unexpected trailing data"
  submit (Name.str root "verified") (mkApp2 (mkConst ``Steps) c c) pr

end StripReplay
