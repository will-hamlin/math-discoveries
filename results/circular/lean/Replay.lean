import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Check

/-! The file contains only an automaton. Explore its finite set of reachable
scan states to construct proof terms. Neither exploration nor parsing is
trusted. Each row has to prove the local Boolean check by reflexivity. -/
open Lean Elab Command Circular
namespace VerifyCircular

private def parseMachine (s : String) : CommandElabM Machine := do
  let raw := ((s.trimAscii.toString.splitOn "\n").map String.trimAscii).toArray
  let lines := raw
  let width := 8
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
  return ⟨bits,table,finals⟩

private def key (s : Circular.State) := (s.p,s.i,s.b,stamp s.r)

private def explore (a : Machine) (f w : Nat) : CommandElabM (Array Expr × Array Nat) := do
  let mut rows := #[]
  let mut dests := #[]
  let mut found := (∅ : Std.HashMap (Nat × Nat × Nat × Nat) Nat).insert (key (Circular.first a f w)) 0
  let mut states := #[Circular.first a f w]
  for i in [:16777216] do
    if h : i < states.size then
      let s := states[i]
      let mut d := 0
      for x in [:8] do
        let v := s.b + gap s.p x
        if v ≤ 1 then
          let t := step a s x v
          let k := key t
          let j := found.getD k states.size
          if j == states.size then
            if j ≥ 16777216 then throwError "Need more than 24 bits per destination"
            found := found.insert k j
            states := states.push { t with r := t.r.eraseDups }
          d := d ||| (j <<< (24*x))
      rows := rows.push (mkApp4 (mkConst ``Circular.State.mk) (mkRawNatLit s.p)
        (mkRawNatLit s.i) (mkRawNatLit s.b) (toExpr s.r))
      dests := dests.push d
    else break
  return (rows,dests)

private def rowName (root : Name) (i : Nat) := Name.str root ("entry" ++ toString i)

private partial def buildTree (a f w b : Expr) (name : Name) (rows : Array Expr)
    (pos stride count : Nat) : Expr × Expr :=
  if count ≤ 1 then
    (mkApp (mkConst ``Book.page) rows[pos]!, mkConst (rowName name pos))
  else
    let (l,p) := buildTree a f w b name rows pos (2*stride) ((count+1)/2)
    let (r,q) := buildTree a f w b name rows (pos+stride) (2*stride) (count/2)
    (mkApp2 (mkConst ``Book.join) l r, mkApp8 (mkConst ``check_join) a f w b l r p q)

private def submit (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl {name := name,levelParams := [],type := ty,value := val}

private def define (name : Name) (ty : Name) (v : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name := name,levelParams := [],type := mkConst ty,value := v,hints := .abbrev,safety := .safe}

elab "#circular_table " path:str " as " label:ident : command => do
  let m ← parseMachine (← IO.FS.readFile path.getString)
  define label.getId ``Machine (mkApp3 (mkConst ``Machine.mk) (mkRawNatLit m.bits)
    (mkRawNatLit m.table) (mkRawNatLit m.finals))

elab "#check_seam " path:str " for " machine:ident " with " fr:num "," wd:num
    " as " label:ident : command => do
  let root := label.getId
  let book := Name.str root "book"
  let m ← parseMachine (← IO.FS.readFile path.getString)
  let (rows,dests) ← explore m fr.getNat wd.getNat
  IO.println s!"Checking {root} on {rows.size} states"
  (← IO.getStdout).flush
  let a := mkConst machine.getId
  let f := mkRawNatLit fr.getNat
  let w := mkRawNatLit wd.getNat
  let b := mkConst book
  let (t,proof) := buildTree a f w b root rows 0 1 rows.size
  define book ``Book t
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for i in [:rows.size] do
    let r := rows[i]!
    let val := mkApp7 (mkConst ``check_page) a f w b r (mkRawNatLit dests[i]!) yes
    let ty := mkApp5 (mkConst ``Checked) a f w b (mkApp (mkConst ``Book.page) r)
    submit (rowName root i) ty val
    if (i+1) % 500 == 0 || i+1 == rows.size then
      IO.println s!"Kernel checked {i+1} of {rows.size} scan states"
      (← IO.getStdout).flush
  submit (Name.str root "verified") (mkApp5 (mkConst ``Checked) a f w b b) proof

end VerifyCircular
