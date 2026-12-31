import Layers
import Covers

/-! Finite consequences of the deletion criterion. In particular,
if every deletion is additive, the only way to have the all-ones
direction as the unique nonzero invariant is ordinary proper Nim. -/

namespace SetNim

variable {n : Nat} {g : Game n} {x y z : V n}

def LocalAdd (g : Game n) :=
  ∀ i, ∀ x y : V n, x i=0 → y i=0 → P g x → P g y → P g (x+y)

theorem local_cancel (add : LocalAdd g) (i) (a : x i=0) (b : y i=0) (py : P g y) :
    P g (x+y) ↔ P g x := by
  refine ⟨?_,fun t => add i x y a b t py⟩
  intro p
  apply Classical.byContradiction
  intro no
  obtain ⟨w,m,t⟩ := reply no
  have k : w i=0 := by
    obtain ⟨d,_,_,e⟩ := m
    rw [e,plus] at a
    omega
  exact apart p (add i w y k b t py) (m.add y)

/-- In the additive deletions case, a binary loss has a losing
complement whenever the all-ones position loses. -/
theorem opposite (add : LocalAdd g) (oneP : P g 1) (bit : Binary z) (p : P g z) :
    P g (1-z) := by
  apply Classical.byContradiction
  intro k
  obtain ⟨w,⟨d,ne,f,e⟩,v⟩ := reply k
  have tot : z+w+d=1 := by
    rw [assoc,←e]
    exact rest (show z ≤ 1 from bit)
  have q : ∃ i, d i ≠ 0 := Classical.byContradiction fun bad =>
    ne (funext fun i => Classical.byContradiction fun t => bad ⟨i,t⟩)
  obtain ⟨i,m⟩ := q
  have val := congrFun tot i
  simp only [plus,one] at val
  have r := add i z w (by omega) (by omega) p v
  exact apart oneP r ⟨d,ne,f,tot.symm⟩

theorem binary_lift (hn : 0<n) (add : LocalAdd g) (a : Invariant g 1)
    (bit : Binary z) (ne : z≠0) (p : P g z) : Invariant g z := by
  have pc := opposite add (invariant_sums (.single a)) bit p
  apply from_deletions hn a bit ne
  intro i x t
  have py : P g (across z i) := by unfold across; split <;> assumption
  exact local_cancel add i t (across_zero z i) py

/-- This direction is valid with no closure assumption. -/
theorem generate_from_circuits (all : ∀ f, Circuit g f → Invariant g f) : Generated g := by
  intro x
  refine ⟨?_, invariant_sums⟩
  intro p
  obtain ⟨y,d,a,m,rfl⟩ := peel g x
  have sy : SumOf (Invariant g) y := by
    clear p
    induction a with
    | nil => exact .nil
    | cons t _ ih => exact .cons (all _ t) ih
  have z : d=0 := Classical.byContradiction fun ne =>
    apart p (invariant_sums sy) ⟨d,ne,m,rfl⟩
  rw [z,add_zero]
  exact sy

theorem additive_lift (hn : 0<n) (add : LocalAdd g) (a : Invariant g 1) :
    Generated g :=
  generate_from_circuits fun _ h => binary_lift hn add a h.bit h.live h.loses

/-- Proper Nim means that every proper subset can move together,
and the entire set cannot. -/
def ProperNim (g : Game n) := ∀ d, g.face d ↔ Boundary d

theorem necessary (hn : 0<n) (add : LocalAdd g) (h : OnlyOne g) : ProperNim g := by
  have p : P g 1 := invariant_sums (.single h.1)
  intro d
  constructor
  · intro f
    apply Classical.byContradiction
    intro t
    have m : g.face 1 := g.down f (fun i _ q => t ⟨i,q⟩)
    exact apart p (origin g) ⟨1,h.1.1,m,(zero_add _).symm⟩
  · rintro ⟨i,e⟩
    apply Classical.byContradiction
    intro w
    obtain ⟨z,t,l⟩ := find_circuit w
    have u := h.2 z (binary_lift hn add h.1 t.bit t.live t.loses)
    have := l i
    rw [u,one,e] at this
    omega

theorem proper_loss (hn : 0<n) (a : ProperNim g) (x : V n) :
    P g x ↔ ∃ t, x=flat n t := by
  apply identify
  · rintro _ _ ⟨t,rfl⟩ ⟨s,rfl⟩ ⟨d,ne,f,e⟩
    obtain ⟨i,u⟩ := (a d).mp f
    have z := congrFun e i
    simp only [plus,value,u] at z
    apply ne
    funext j
    have := congrFun e j
    simp only [plus,value] at this
    rw [zero]
    omega
  · intro y no
    obtain ⟨b,t,bdy,e⟩ := basepoint hn y
    have ne : b ≠ 0 := fun k => no ⟨t,by rw [e,k,zero_add]⟩
    exact ⟨flat n t,⟨b,ne,(a b).mpr bdy,e.trans (comm _ _)⟩,⟨t,rfl⟩⟩

theorem proper_only (hn : 0<n) (a : ProperNim g) : OnlyOne g := by
  have main : Invariant g 1 := by
    apply (all_ones hn).mpr
    intro x y t bx by' px py _ m
    obtain ⟨s,rfl⟩ := (proper_loss hn a x).mp px
    exact apart ((proper_loss hn a _).mpr ⟨s+t,rfl⟩) py m
  refine ⟨main,?_⟩
  intro z h
  obtain ⟨s,rfl⟩ := (proper_loss hn a z).mp (invariant_sums (.single h))
  have u := h.2.1 ⟨0,hn⟩
  rw [value] at u
  have k : s ≠ 0 := fun e => h.1 (by rw [e,flat_zero])
  have e : s=1 := by omega
  rw [e]
  rfl

theorem additive_deletions (hn : 0<n) (add : LocalAdd g) :
    OnlyOne g ↔ ProperNim g :=
  ⟨necessary hn add,proper_only hn⟩

end SetNim
