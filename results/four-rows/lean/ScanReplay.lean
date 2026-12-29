import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Invariant

/-! The file contains only an automaton. Explore its finite set of reachable
scan states to construct proof terms. Neither exploration nor parsing is
trusted. Each row has to prove the local Boolean check by reflexivity. -/
open Lean Elab Command Strip.Scan
namespace VerifyScan

private def parseMachine (s : String) : CommandElabM Machine := do
  let lines := ((s.trimAscii.toString.splitOn "\n").map String.trimAscii).toArray
  if lines.size == 0 || lines.size > 128 then throwError "Expected 1 to 128 rows"
  let mut table := 0
  let mut finals := 0
  for i in [:lines.size] do
    let ns := ((lines[i]!.toString.splitOn " ").map String.toNat!).toArray
    if ns.size != 17 || ns[16]! > 1 then throwError "Invalid row {i}"
    for j in [:16] do
      if ns[j]! >= lines.size then throwError "Invalid destination in row {i}"
      table := table ||| (ns[j]! <<< (7 * (16*i+j)))
    finals := finals ||| (ns[16]! <<< i)
  return ⟨table,finals⟩

private def key (s : Strip.Scan.State) := (s.p,s.i,stamp s.r)

private def explore (a : Machine) : CommandElabM (Array Expr × Array Nat) := do
  let mut rows := #[]
  let mut dests := #[]
  let mut found := (∅ : Std.HashMap (Nat × Nat × Nat) Nat).insert (key initial) 0
  let mut states := #[initial]
  for i in [:2048] do
    if h : i < states.size then
      let s := states[i]
      let mut d := 0
      for x in [:16] do
        if allowed s.p x then
          let t := advance a s x
          let k := key t
          let j := found.getD k states.size
          if j == states.size then
            if j ≥ 2048 then throwError "Need more than eleven bits per destination"
            found := found.insert k j
            states := states.push { t with r := t.r.eraseDups }
          d := d ||| (j <<< (11*x))
      rows := rows.push (mkApp3 (mkConst ``Strip.Scan.State.mk) (mkRawNatLit s.p)
        (mkRawNatLit s.i) (toExpr s.r))
      dests := dests.push d
  return (rows,dests)

private def rowName (root : Name) (i : Nat) := Name.str root ("entry" ++ toString i)

private partial def buildTree (a b : Expr) (name : Name) (rows : Array Expr)
    (pos stride count : Nat) : Expr × Expr :=
  if count ≤ 1 then
    (mkApp (mkConst ``Book.page) rows[pos]!, mkConst (rowName name pos))
  else
    let (l,p) := buildTree a b name rows pos (2*stride) ((count+1)/2)
    let (r,q) := buildTree a b name rows (pos+stride) (2*stride) (count/2)
    (mkApp2 (mkConst ``Book.join) l r, mkApp6 (mkConst ``check_join) a b l r p q)

private def submit (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl {name := name,levelParams := [],type := ty,value := val}

private def define (name : Name) (ty : Name) (v : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name := name,levelParams := [],type := mkConst ty,value := v,hints := .abbrev,safety := .safe}

elab "#verify_scan " path:str " as " label:ident : command => do
  let root := label.getId
  let book := Name.str root "book"
  let m ← parseMachine (← IO.FS.readFile path.getString)
  let (rows,dests) ← explore m
  let a := mkConst root
  let b := mkConst book
  let (t,proof) := buildTree a b root rows 0 1 rows.size
  define root ``Machine (mkApp2 (mkConst ``Machine.mk) (mkRawNatLit m.table) (mkRawNatLit m.finals))
  define book ``Book t
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for i in [:rows.size] do
    let r := rows[i]!
    let val := mkApp5 (mkConst ``check_page) a b r (mkRawNatLit dests[i]!) yes
    let ty := mkApp3 (mkConst ``Checked) a b (mkApp (mkConst ``Book.page) r)
    submit (rowName root i) ty val
    if (i+1) % 100 == 0 || i+1 == rows.size then
      IO.println s!"Kernel checked {i+1} of {rows.size} scan states"
      (← IO.getStdout).flush
  submit (Name.str root "verified") (mkApp3 (mkConst ``Checked) a b b) proof

end VerifyScan
