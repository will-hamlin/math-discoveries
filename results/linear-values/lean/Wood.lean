import SumOn

/-! A rooted forest. Every vertex has its ordinary list of children in a fixed order. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

inductive Form where
  | nil
  | branch (head rest : Form)
  deriving DecidableEq

def Form.count : Form → Nat
  | .nil => 0
  | .branch a b => 1+a.count+b.count

def pack : List Form → Form
  | [] => .nil
  | a::b => .branch a (pack b)

theorem pack_inj {a b : List Form} (h : pack a=pack b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [pack]
  | cons x a ih =>
    cases b with
    | nil => simp [pack] at h
    | cons y b =>
      simp only [pack,Form.branch.injEq] at h
      rw [h.1,ih h.2]

theorem pack_sum {V : Type} (xs : List V) (f : V → Form) :
    (pack (xs.map f)).count=total xs (fun x => 1+(f x).count) := by
  induction xs <;> simp_all [pack,Form.count]

structure Roots (V : Type) where
  parent : V → Option V
  depth : V → Nat
  bound : Nat
  level : ∀ x, depth x≤bound
  rises : ∀ x y, parent x=some y → depth x=depth y+1

namespace Roots
variable {V : Type} (F : Roots V) {x y : V}

def edges : Graph V := fun x y => F.parent x=some y ∨ F.parent y=some x
def child (x y : V) := F.parent y=some x

theorem simple : Simple F.edges := by
  constructor
  · intro x e
    have a := F.rises x x (e.elim id id); omega
  · intro x y; exact or_comm

theorem level_up (h : F.child x y) : F.depth y=F.depth x+1 :=
  F.rises y x h

theorem desc (h : F.child x y) : F.bound-F.depth y<F.bound-F.depth x := by
  have := F.level y; have := F.level_up h; omega

variable [Covered V]

def shape (x : V) : Form :=
  pack ((elems (F.child x)).attach.map (fun y : {u // u ∈ elems (F.child x)} => shape y.val))
termination_by F.bound-F.depth x
decreasing_by exact F.desc (inside.mp y.property)

theorem layout (x : V) : F.shape x=pack ((elems (F.child x)).map F.shape) := by
  rw [shape]
  simp

theorem scale (x : V) :
    (F.shape x).count=mass (F.child x) (fun y => 1+(F.shape y).count) := by
  rw [F.layout x,pack_sum]; rfl

/-- A live vertex contains at least one marked descendant, possibly itself. -/
def live (A : SetOf V) (x : V) : Prop :=
  A x ∨ ∃ y, ∃ _h : F.child x y, live A y
termination_by F.bound-F.depth x
decreasing_by exact F.desc (by assumption)

omit [Covered V] in
theorem marked (A : SetOf V) : sub A (F.live A) := by
  intro x a
  rw [live]; exact .inl a

omit [Covered V] in
theorem above {A : SetOf V} (h : F.child x y) (u : F.live A y) : F.live A x := by
  rw [live]; exact .inr ⟨y,h,u⟩

def wt (A : SetOf V) (x : V) := if F.live A x then 0 else 1+(F.shape x).count

def along (A : SetOf V) (x : V) := size (fun y => F.child x y ∧ F.live A y)

theorem sum_children (f : V → Nat) :
    mass (all V) (fun x => mass (F.child x) f)≤mass (all V) f := by
  have a (x) : mass (F.child x) f =
      mass (all V) (fun y => if F.child x y then f y else 0) := (of_all _ _).symm
  rw [mass_same (P:=all V) (f:=fun x => mass (F.child x) f)
    (g:=fun x => mass (all V) (fun y => if F.child x y then f y else 0)) (fun x _ => a x)]
  unfold mass
  rw [t_cross (f:=fun x y => if F.child x y then f y else 0)]
  apply t_le
  intro y _
  change mass (all V) (fun x => if F.child x y then f y else 0)≤f y
  rw [of_all (fun x => F.child x y) (fun _ => f y),mass_const]
  cases h : F.parent y with
  | none =>
    rw [zero.mpr (show ∀ x, ¬F.child x y by simp [child,h]),Nat.mul_zero]
    exact Nat.zero_le _
  | some v =>
    have e : (fun x => F.child x y)=single v := by
      funext x; simp [child,h,single,eq_comm]
    rw [e,show size (single v)=1 from unit _,Nat.mul_one]; exact Nat.le_refl _

end Roots

end
end StoneValues.Linear.Wood
