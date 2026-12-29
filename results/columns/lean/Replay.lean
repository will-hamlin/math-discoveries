import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Invariant

/-! The file contains only an automaton. Explore its finite set of reachable
scan states to construct proof terms. Neither exploration nor parsing is
trusted. Each row has to prove the local Boolean check by reflexivity. -/
open Lean Elab Command Chain
namespace VerifyColumns

private def parseMachine (s : String) : CommandElabM Machine := do
  let raw := ((s.trimAscii.toString.splitOn "\n").map String.trimAscii).toArray
  let g := (raw[0]!.toString.splitOn " ").map String.toNat!
  if g.isEmpty || g.length > 8 then throwError "Supply one to eight neighbor masks"
  let lines := raw.extract 1 raw.size
  let width := Chain.size g
  let bits := Nat.log2 lines.size + 1
  if lines.size == 0 || lines.size > 65536 then throwError "Expected 1 to 65536 rows"
  let mut table := 0
  let mut finals := 0
  for i in [:lines.size] do
    let ns := ((lines[i]!.toString.splitOn " ").map String.toNat!).toArray
    if ns.size != width+1 || ns[width]! > 1 then throwError "Invalid row {i}"
    for j in [:width] do
      if ns[j]! >= lines.size then throwError "Invalid destination in row {i}"
      table := table ||| (ns[j]! <<< (bits * (width*i+j)))
    finals := finals ||| (ns[width]! <<< i)
  return ⟨g,bits,table,finals⟩

private def key (s : Chain.State) := (s.p,s.i,stamp s.r)

private def explore (a : Machine) : CommandElabM (Array Expr × Array Nat) := do
  let mut rows := #[]
  let mut dests := #[]
  let mut found := (∅ : Std.HashMap (Nat × Nat × Nat) Nat).insert (key (initial a.g)) 0
  let mut states := #[initial a.g]
  for i in [:16777216] do
    if h : i < states.size then
      let s := states[i]
      let mut d := 0
      for x in [:Chain.size a.g] do
        if allowed a.g s.p x then
          let t := advance a s x
          let k := key t
          let j := found.getD k states.size
          if j == states.size then
            if j ≥ 16777216 then throwError "Need more than 24 bits per destination"
            found := found.insert k j
            states := states.push { t with r := t.r.eraseDups }
          d := d ||| (j <<< (24*x))
      rows := rows.push (mkApp3 (mkConst ``Chain.State.mk) (mkRawNatLit s.p)
        (mkRawNatLit s.i) (toExpr s.r))
      dests := dests.push d
    else break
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
  IO.println s!"Checking {root} on {rows.size} states"
  (← IO.getStdout).flush
  let a := mkConst root
  let b := mkConst book
  let (t,proof) := buildTree a b root rows 0 1 rows.size
  define root ``Machine (mkApp4 (mkConst ``Machine.mk) (toExpr m.g) (mkRawNatLit m.bits) (mkRawNatLit m.table) (mkRawNatLit m.finals))
  define book ``Book t
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for i in [:rows.size] do
    let r := rows[i]!
    let val := mkApp5 (mkConst ``check_page) a b r (mkRawNatLit dests[i]!) yes
    let ty := mkApp3 (mkConst ``Checked) a b (mkApp (mkConst ``Book.page) r)
    submit (rowName root i) ty val
    if (i+1) % 250 == 0 || i+1 == rows.size then
      IO.println s!"Kernel checked {i+1} of {rows.size} scan states"
      (← IO.getStdout).flush
  submit (Name.str root "verified") (mkApp3 (mkConst ``Checked) a b b) proof

end VerifyColumns
