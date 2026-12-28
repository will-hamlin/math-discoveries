import Lean.Elab.BuiltinEvalCommand
import Lean.AddDecl
import Packed
import Combine

/- Build proof terms from integers. Each row is an application of Packed.found,
   a reflected previous result, or a union of independent pieces. The kernel
   checks the target, the prerequisites and every computation in the term.
   Neither the emitter nor its input file is trusted as an oracle. -/
open Lean Elab Command LinkStones Packed
namespace Replay

def mask (x : Nat) : Board := BitVec.ofNat 64 x
def pattern (w b : Nat) : Q := (mask w,mask b)
theorem leafOK (q : Q) (h : Ready q) : Sound (.leaf q) := h
theorem forkOK (a b : Tree) (ha : Sound a) (hb : Sound b) :
    Sound (.branch a b) := And.intro ha hb
theorem base (w : Nat) : Ready (pattern w 0) := empty_boundary (mask w)

private def word (bytes : ByteArray) (offset : Nat) : Nat :=
  (bytes.extract (8*offset) (8*offset+8)).toUInt64LE!.toNat

/-- Pack sparse (lane, reply, destination) triples by concatenating halves. -/
private partial def pack (bytes : ByteArray) (p count : Nat) : Nat × Nat × Nat :=
  if count ≤ 1 then
    (word bytes p,word bytes (p+1),word bytes (p+2))
  else
    let k := count/2
    let (i,r,a) := pack bytes p k
    let (j,s,b) := pack bytes (p+3*k) (count-k)
    let d := 64*(j-i)
    (i,r ||| (s <<< d),a ||| (b <<< d))

private def rowName (group : Name) (i : Nat) : Name := Name.str group ("r" ++ toString i)
private def pat (w b : Nat) : Expr :=
  mkApp2 (mkConst ``pattern) (mkRawNatLit w) (mkRawNatLit b)

private def prior (group : Name) (bytes : ByteArray) (rows : Array Expr)
    (p : Nat) : Expr × Expr :=
  let j := word bytes p
  let w := word bytes (p+1)
  if j == 0 then (pat w 0, mkApp (mkConst ``base) (mkRawNatLit w))
  else (rows[j-1]!, mkConst (rowName group j))

/-- A decision tree over the low bits of a lane's destination number.
    A nonzero entry names a previous theorem. Zero names a trivial end case. -/
private partial def tree (group : Name) (bytes : ByteArray) (rows : Array Expr)
    (p stride count : Nat) : Expr × Expr :=
  if count ≤ 1 then
    let (q,h) := prior group bytes rows p
    (mkApp (mkConst ``Tree.leaf) q, mkApp2 (mkConst ``leafOK) q h)
  else
    let (a,h) := tree group bytes rows p (2*stride) ((count+1)/2)
    let (b,k) := tree group bytes rows (p+stride) (2*stride) (count/2)
    (mkApp2 (mkConst ``Tree.branch) a b, mkApp4 (mkConst ``forkOK) a b h k)

private def refl (ty val : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty val

elab "#replay_boards " path:str " as " label:ident " through " last:num : command => do
  let group := label.getId
  let bytes ← IO.FS.readBinFile path.getString
  let mut rows : Array Expr := #[]
  let mut p := 0
  let limit := last.getNat
  for i in [1:limit+1] do
    if 8*(p+4) > bytes.size then throwError "Missing pattern {i}"
    let w := word bytes p
    let b := word bytes (p+1)
    let nt := word bytes (p+2)
    let nr := word bytes (p+3)
    p := p+4
    let q := pat w b
    let ok := refl (mkConst ``Bool) (mkConst ``Bool.true)
    let (proof,next) ← if nt != 0 then do
        if nr == 0 || 8*(p+2*nt+3*nr) > bytes.size then
          throwError "Invalid record size at {i}"
        let (t,h) := tree group bytes rows p 2 nt
        let (first,rs,ids) := pack bytes (p+2*nt) nr
        let piv := ((List.range 64).filter fun j => b.testBit j).reverse
        let rs' := mkRawNatLit (rs <<< (64*first))
        let ids' := mkRawNatLit (ids <<< (64*first))
        let cov := refl (mkConst ``Board) (mkApp (mkConst ``mask) (mkRawNatLit b))
        pure (mkAppN (mkConst ``found) #[q, toExpr piv, rs', ids', t, h, cov, ok],
          p+2*nt+3*nr)
      else if nr == 1 && 8*(p+4) ≤ bytes.size then do
        let (a,ha) := prior group bytes rows p
        let (z,hz) := prior group bytes rows (p+2)
        pure (mkApp5 (mkConst ``join_ready) a z ha hz ok, p+4)
      else if nr == 2 && 8*(p+2) ≤ bytes.size then do
        let (a,ha) := prior group bytes rows p
        let code := mkRawNatLit (word bytes (p+1))
        pure (mkApp3 (mkConst ``Bits.oriented) a code ha, p+2)
      else throwError "Invalid operation at {i}"
    p := next
    liftCoreM <| addDecl <| .thmDecl {
      name := rowName group i, levelParams := []
      type := mkApp (mkConst ``Ready) q, value := proof }
    rows := rows.push q
    if i % 500 == 0 || i == limit then
      IO.println s!"Checked pattern {i} of {limit}"
      (← IO.getStdout).flush
  if p*8 != bytes.size then throwError "Unexpected data after the last pattern"

end Replay
