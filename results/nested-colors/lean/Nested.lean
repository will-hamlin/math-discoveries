import Order
/-! A position is a list of colors in order from most constrained to least.
The pair (x,d) represents x tokens. It increases the cumulative quota
by d+1. Thus every successive quota is positive and strictly increasing. -/
namespace Nested
open Seven.Clock
set_option maxHeartbeats 1400000

abbrev Board := List (Nat × Nat)

def mass : Board → Nat
  | [] => 0
  | i::x => i.1+mass x

def cap : Board → Nat
  | [] => 0
  | i::x => i.2+1+cap x

@[simp] theorem mass_add (x y : Board) : mass (x++y)=mass x+mass y := by
  induction x <;> simp_all [mass,Nat.add_assoc]
@[simp] theorem cap_add (x y : Board) : cap (x++y)=cap x+cap y := by
  induction x <;> simp_all [cap,Nat.add_assoc]

theorem cap_pos {x : Board} (h : x≠[]) : 0<cap x := by
  cases x with
  | nil => contradiction
  | cons n x => rw [cap];omega

/-- Unused quota s from earlier colors carries to later colors. A Cut
also permits taking nothing. A game move must take at least one token. -/
inductive Cut : Nat → Board → Board → Prop
  | nil (s : Nat) : Cut s [] []
  | cons {s d n m x y} (l : m≤n) (u : n≤s+d+1+m)
      (h : Cut (s+d+1+m-n) x y) : Cut s ((n,d)::x) ((m,d)::y)

def go (x y : Board) : Prop := Cut 0 x y ∧ mass y<mass x

theorem down (x y : Board) (g : go x y) : mass y<mass x := g.2

noncomputable def length (x : Board) := value go mass down x

theorem law (x : Board) :
    Rule (fun j => ∃ y, go x y ∧ length y=j) (length x) := rule go mass down x

theorem idle (s : Nat) (x : Board) : Cut s x x := by
  induction x generalizing s with
  | nil => exact .nil s
  | cons i x ih => exact .cons (Nat.le_refl _) (by omega) (ih _)

theorem Cut.info {s : Nat} {x y : Board} (h : Cut s x y) :
    cap x=cap y ∧ x.length=y.length ∧ mass y≤mass x ∧ mass x≤mass y+s+cap x := by
  induction h with
  | nil => simp [cap,mass]
  | cons l u h ih => simp only [cap,mass,List.length_cons];omega

theorem Cut.le {s t : Nat} {x y : Board} (h : Cut s x y) (g : s≤t) : Cut t x y := by
  induction h generalizing t with
  | nil => exact .nil t
  | cons l u _ ih => exact .cons l (by omega) (ih (by omega))

theorem Cut.join {s : Nat} {a b u v : Board} (h : Cut s a u)
    (g : Cut (s+cap a+mass u-mass a) b v) : Cut s (a++b) (u++v) := by
  induction h with
  | nil => exact g
  | @cons s d n m a u l e h ih =>
    refine .cons l e (ih ?_)
    simp only [cap,mass] at g
    exact g.le (by omega)

theorem Cut.split {s : Nat} {a b y : Board} (h : Cut s (a++b) y) :
    ∃ u v, y=u++v ∧ Cut s a u ∧ Cut (s+cap a+mass u-mass a) b v := by
  induction a generalizing s y with
  | nil => exact ⟨[],y,rfl,.nil _,h⟩
  | cons i a ih =>
    obtain ⟨n,d⟩ := i
    cases h with
    | @cons _ _ _ m _ w l e h =>
      obtain ⟨u,v,rfl,f,g⟩ := ih h
      refine ⟨(m,d)::u,v,rfl,.cons l e f,g.le ?_⟩
      simp only [cap,mass];omega

theorem Cut.back {s : Nat} {x u v : Board} (h : Cut s x (u++v)) :
    ∃ a b,x=a++b ∧ Cut s a u ∧ Cut (s+cap a+mass u-mass a) b v := by
  induction u generalizing s x with
  | nil => exact ⟨[],x,rfl,.nil _,h⟩
  | cons i u ih =>
    obtain ⟨m,d⟩ := i
    cases h with
    | @cons _ _ n _ w _ l e h =>
      obtain ⟨a,b,rfl,f,g⟩ := ih h
      refine ⟨(n,d)::a,b,rfl,.cons l e f,g.le ?_⟩
      simp only [cap,mass];omega

theorem play {x : Board} (h : 0<mass x) : ∃ y,go x y := by
  induction x with
  | nil => simp [mass] at h
  | cons i x ih =>
    obtain ⟨n,d⟩ := i
    cases n with
    | zero =>
      obtain ⟨y,g,t⟩ := ih (by simp [mass] at h;exact h)
      exact ⟨(0,d)::y,.cons (by omega) (by omega) (g.le (by omega)),by simp [mass,t]⟩
    | succ n =>
      exact ⟨(n,d)::x,.cons (by omega) (by omega) (idle _ _),by simp [mass]⟩

end Nested
