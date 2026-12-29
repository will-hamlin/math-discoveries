import Extend

/-! Small witnesses for reductions to a finite family of patterns.
The binary catalog uses the low bit of an index at each fork. A bad
index can at most name another pattern with its own verified proof. -/
namespace Strip
set_option linter.unusedSimpArgs false

structure Tile where
  x : Pos
  e : Nat
  a : Nat
  deriving Repr

def Tile.holds (t : Tile) (n : Nat) := Lift n t.a t.x t.e

inductive Catalog where
  | leaf (value : Tile)
  | fork (lo hi : Catalog)

namespace Catalog

def get : Catalog → Nat → Tile
  | .leaf t, _ => t
  | .fork l r, i => if i % 2 == 0 then l.get (i/2) else r.get (i/2)

def all : Catalog → Nat → Prop
  | .leaf t, n => t.holds n
  | .fork l r, n => l.all n ∧ r.all n

theorem at_index {c : Catalog} {n : Nat} (h : c.all n) (i : Nat) : (c.get i).holds n := by
  induction c generalizing i with
  | leaf t => exact h
  | fork l r hl hr =>
    rw [all] at h
    rw [get]
    split
    · exact hl h.1 _
    · exact hr h.2 _

theorem zero (c : Catalog) : c.all 0 := by
  induction c with
  | leaf t => exact fun _ _ => robust_zero _ _
  | fork l r hl hr => exact ⟨hl,hr⟩

end Catalog

inductive Recipe where
  | stop
  | ref (id blocks offset : Nat)
  | trim (q : Recipe)
  | leaf (u i : Nat) (q : Recipe)
  | cut (first : Bool) (u : Pos) (p q : Recipe)

def fits (t : Tile) (a : Nat) (x : Pos) (e m d : Nat) : Prop :=
  (a = 0 ∨ t.a ≠ 0 ∧ a = t.a + 25*m + d) ∧
  x = shift (pad t.x (cap t.a m)) d ∧ e = t.e <<< d

def canCut (x y : Pos) :=
  sub x.w y.w ∧ sub x.b y.b ∧ apart (near x.size) (y.w ∖ₘ x.w)

def canErase (x : Pos) (a e u i : Nat) :=
  sub u x.w ∧ apart u (2^i) ∧ near u &&& x.size = 2^i ∧
  sub (tip u i) x.w ∧ apart (tip u i) e ∧ Away a u ∧ Below a (tip u i)

instance (t : Tile) (a : Nat) (x : Pos) (e m d : Nat) : Decidable (fits t a x e m d) := by
  unfold fits
  infer_instance
instance (x y : Pos) : Decidable (canCut x y) := by unfold canCut; infer_instance
instance (x : Pos) (a e u i : Nat) : Decidable (canErase x a e u i) := by
  unfold canErase
  infer_instance

def reduce (c : Catalog) (a : Nat) (x : Pos) (e : Nat) : Recipe → Bool
  | .stop => decide (x.b = 0 ∧ e = 0)
  | .ref id m d => decide (fits (c.get id) a x e m d)
  | .trim q => decide (Away a (isolates x)) &&
      reduce c a (trimmed x) (e ∖ₘ isolates x) q
  | .leaf u i q => decide (canErase x a e u i) &&
      reduce c a (erase x (tip u i)) e q
  | .cut true y p q => decide (canCut y x ∧ Away a (outside y x).w ∧ Away a x.b ∧ Below a e) &&
      reduce c a y (guards y x e) p &&
      reduce c 0 (outside y x) (e ∖ₘ y.w) q
  | .cut false y p q => decide (canCut y x ∧ Away a y.size ∧ Below a y.w) &&
      reduce c 0 y (guards y x e) p &&
      reduce c a (outside y x) (e ∖ₘ y.w) q

theorem reduction {c : Catalog} {n a e : Nat} {x : Pos} {r : Recipe} (known : c.all n)
    (h : reduce c a x e r = true) : Lift n a x e := by
  induction r generalizing a x e with
  | stop =>
    simp only [reduce,decide_eq_true_eq] at h
    obtain ⟨hb,rfl⟩ := h
    cases x with
    | mk w b => dsimp only at hb; subst b; exact lift_inert _ _ _
  | ref id m d =>
    simp only [reduce,decide_eq_true_eq] at h
    obtain ⟨grow,rfl,rfl⟩ := h
    exact lift_match (Catalog.at_index known id) m d grow
  | trim q ih =>
    simp only [reduce,Bool.and_eq_true,decide_eq_true_eq] at h
    exact lift_trim h.1 (ih h.2)
  | leaf u i q ih =>
    simp only [reduce,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hu,hv,hn,ha,hp,g,b⟩,z⟩ := h
    exact lift_leaf ⟨hu,hv,hn⟩ ha hp g b (ih z)
  | cut first y p q ih ig =>
    cases first <;> simp only [reduce,Bool.and_eq_true,decide_eq_true_eq] at h
    · obtain ⟨⟨⟨⟨hw,hb,hn⟩,g,b⟩,p⟩,q⟩ := h
      exact lift_rest ⟨hw,hb,hn⟩ g b (ih p) (ig q)
    · obtain ⟨⟨⟨⟨hw,hb,hn⟩,g,b,l⟩,p⟩,q⟩ := h
      exact lift_first ⟨hw,hb,hn⟩ g b l (ih p) (ig q)

end Strip
