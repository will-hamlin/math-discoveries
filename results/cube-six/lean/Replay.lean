import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Batches
import Symmetry

/-! Read finite strategy data and build proof terms. All declarations
pass through Lean's kernel. Malformed data cannot justify a false move,
a missing branch or an invalid relabeling. -/
open Lean Elab Command CubeSix CubePack
namespace Replay

def mask (w : Nat) : Board := BitVec.ofNat 64 w

theorem empty : Cold (mask 0) := independent_cold (by decide)
theorem yes (w : Board) (h : Cold w) : Sound (.leaf w) := h
theorem both (a b : Tree) (ha : Sound a) (hb : Sound b) :
    Sound (.branch a b) := And.intro ha hb

private def word (bytes : ByteArray) (p : Nat) : Nat :=
  (bytes.extract (8*p) (8*p+8)).toUInt64LE!.toNat

private def lit (x : Nat) := mkApp (mkConst ``mask) (mkRawNatLit x)
private def rowName (group : Name) (i : Nat) := Name.str group ("r" ++ toString i)
private def refl (ty val : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty val
private def ok := refl (mkConst ``Bool) (mkConst ``Bool.true)

private def declare (name : Name) (w proof : Expr) (k : Nat := 0) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl {
    name := name, levelParams := []
    type := if k != 0 then mkApp2 (mkConst ``Answers) (mkApp (mkConst ``allowed) (toExpr k)) w
      else mkApp (mkConst ``Cold) w
    value := proof }

private partial def packed (bytes : ByteArray) (p k : Nat) : Nat × Nat :=
  if k == 0 then (word bytes p,word bytes (p+1))
  else
    let n := 2^(k-1)
    let (a,b) := packed bytes p (k-1)
    let (x,y) := packed bytes (p+2*n) (k-1)
    (a ||| (x <<< (64*n)), b ||| (y <<< (64*n)))

private partial def tree (bytes : ByteArray) (pool : Array (Expr × Expr))
    (p stride count : Nat) : Expr × Expr :=
  if count ≤ 1 then
    let (w,proof) := pool[word bytes p]!
    (mkApp (mkConst ``Tree.leaf) w, mkApp2 (mkConst ``yes) w proof)
  else
    let (a,h) := tree bytes pool p (2*stride) ((count+1)/2)
    let (b,g) := tree bytes pool (p+stride) (2*stride) (count/2)
    (mkApp2 (mkConst ``Tree.branch) a b, mkApp4 (mkConst ``both) a b h g)

private partial def block (bytes : ByteArray) (pool : Array (Expr × Expr))
    (xs w mode : Expr) (size pos fixed : Nat) (piv : List Nat) : Expr × Nat :=
  if piv.length ≤ size then
    let k := word bytes pos
    let (t,h) := tree bytes pool (pos+1) 1 k
    let (rs,ids) := packed bytes (pos+1+k) size
    let pf := mkAppN (mkConst ``CubePack.found)
      #[xs,w,mode,lit fixed,toExpr piv,mkRawNatLit rs,mkRawNatLit ids,t,h,ok]
    (pf,pos+1+k+2*(2^size))
  else
    let j := piv.head!
    let js := piv.tail!
    let (a,p) := block bytes pool xs w mode size pos fixed js
    let (b,q) := block bytes pool xs w mode size p (fixed ||| (1 <<< j)) js
    (mkAppN (mkConst ``CubePack.join) #[xs,w,mode,lit fixed,toExpr js,mkRawNatLit j,a,b],q)

elab "#cube_replay " path:str " as " label:ident : command => do
  let group := label.getId
  let buf ← IO.FS.readBinFile path.getString
  let mut p := 1
  let count := word buf 0
  let mut rows : Array Expr := #[lit 0]
  for i in [1:count+1] do
    let w := lit (word buf p)
    let tag := word buf (p+1)
    let mode := toExpr (tag % 2 == 1)
    let caseNo := tag / 2
    let name := if caseNo == 0 then rowName group i
      else Name.str group ("case" ++ toString caseNo)
    let domain := word buf (p+2)
    let size := word buf (p+3)
    let len := word buf (p+4)
    let piv := ((List.range 64).filter fun j => domain.testBit j).reverse
    if size > piv.length || size > 16 then throwError "Invalid chunk size at {i}"
    p := p+5
    let mut pool := #[(lit 0,mkConst ``empty)]
    for j in [1:len+1] do
      let dest := lit (word buf p)
      let k := word buf (p+1)
      let steps := word buf (p+2)
      if k == 0 || k ≥ i || steps > 100 then throwError "Invalid reference at {i}"
      let moves := (List.range steps).map (fun a => word buf (p+3+a))
      let cert := mkApp3 (mkConst ``carry) (toExpr moves) rows[k]! (mkConst (rowName group k))
      let key := Name.str name ("copy" ++ toString j)
      declare key dest cert
      pool := pool.push (dest,mkConst key)
      p := p + steps + 3
    let xs := if caseNo == 0 then mkApp (mkConst ``List.nil [.zero]) (mkConst ``Board)
      else mkApp (mkConst ``allowed) (toExpr caseNo)
    let (h,next) := block buf pool xs w mode size p 0 piv
    let eq := refl (mkConst ``Board) (lit domain)
    if caseNo != 0 then
      declare name w (mkApp6 (mkConst ``CubePack.finish_except) xs w mode (toExpr piv) h eq) caseNo
    else
      declare name w (mkApp5 (mkConst ``CubePack.finish) w mode (toExpr piv) h eq)
    rows := rows.push w
    p := next
    IO.println s!"Kernel checked row {i} of {count} ({len} relabeled targets)"
    (← IO.getStdout).flush
  if 8*p != buf.size then throwError "Unexpected end of cube table"

end Replay
