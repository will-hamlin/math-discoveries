import Wood

/-! Match equal rooted shapes by the index of the corresponding child. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

namespace Roots
variable {V : Type} [Covered V] (F : Roots V)
variable {p q x : V}

def hop (p q x : V) : V :=
  let i := (elems (F.child p)).idxOf x
  let ys := elems (F.child q)
  if h : i<ys.length then ys[i] else x

theorem hop_self (p x : V) : F.hop p p x=x := by
  simp only [hop]
  split
  · exact List.getElem_idxOf _
  · rfl

theorem align (s : F.shape p=F.shape q) (a : F.child p x) :
    F.child q (F.hop p q x) ∧ F.shape (F.hop p q x)=F.shape x ∧
      F.hop q p (F.hop p q x)=x := by
  rw [F.layout p,F.layout q] at s
  have e := pack_inj s
  let xs := elems (F.child p)
  let ys := elems (F.child q)
  let j := xs.idxOf x
  have eq : xs.length=ys.length := by
    have := congrArg List.length e
    simpa [xs,ys] using this
  have l : j<xs.length := List.idxOf_lt_length_iff.mpr (inside.mpr a)
  have r : j<ys.length := by omega
  have xl : xs[j]=x := List.getElem_idxOf l
  have yr : F.hop p q x=ys[j] := dif_pos r
  rw [yr]
  refine ⟨inside.mp (List.getElem_mem r),?_,?_⟩
  · have y : (xs.map F.shape)[j]'(by simpa using l)=(ys.map F.shape)[j]'(by simpa using r) := by
      change xs.map F.shape=ys.map F.shape at e
      exact List.getElem_of_eq e _
    rw [List.getElem_map,List.getElem_map,xl] at y
    exact y.symm
  · have b : ys.idxOf ys[j]=j := (clean _).idxOf_getElem j r
    change (if h : ys.idxOf ys[j]<xs.length then xs[ys.idxOf ys[j]] else ys[j])=x
    simp only [b,dif_pos l,xl]

def exchange (i j : V) (x : V) : V :=
  if x=i then j else if x=j then i else
  match _h : F.parent x with
  | none => x
  | some p => F.hop p (exchange i j p) x
termination_by F.depth x
decreasing_by have := F.rises x p _h; omega

theorem down (i j : V) {x p : V} (a : x≠i) (b : x≠j) (c : F.parent x=some p) :
    F.exchange i j x=F.hop p (F.exchange i j p) x := by
  rw [exchange,if_neg a,if_neg b]
  split <;> simp_all

theorem start_root (i j : V) {x : V} (a : x≠i) (b : x≠j) (c : F.parent x=none) :
    F.exchange i j x=x := by
  rw [exchange,if_neg a,if_neg b]
  split <;> simp_all

structure Match (o i j : V) : Prop where
  left : F.child o i
  right : F.child o j
  same : F.shape i=F.shape j

variable {F} {o i j : V}

theorem Match.fixed (h : F.Match o i j) (x : V) (u : F.depth x≤F.depth o) :
    F.exchange i j x=x := by
  have hi := F.level_up h.left
  have hj := F.level_up h.right
  have a : x≠i := by intro e; subst x; omega
  have b : x≠j := by intro e; subst x; omega
  rw [exchange,if_neg a,if_neg b]
  split
  · rfl
  · next p t =>
    have l := F.rises x p t
    rw [h.fixed p (by omega),F.hop_self]
termination_by F.depth x
decreasing_by omega

theorem Match.around (h : F.Match o i j) {x : V} (u : F.edges x o) (a : x≠i) (b : x≠j) :
    F.exchange i j x=x := by
  rcases u with l|l
  · rw [F.down i j a b l,h.fixed o (Nat.le_refl _),hop_self]
  · have := F.rises _ _ l
    exact h.fixed x (by omega)

end Roots

end
end StoneValues.Linear.Wood
