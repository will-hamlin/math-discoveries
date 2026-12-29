import Quiet
import Saturation

/-! A tree of diameter at most three, with at least one edge, has
two adjacent vertices a and b such that all other vertices are
pendant at one of them. This includes stars. -/
namespace StoneValues
open Classical Graph
noncomputable section

variable {V : Type}

def Leaves (E : Graph V) (a b x : V) :=
  x≠a ∧ x≠b ∧ ∀ y, E x y ↔ y=a

structure Double (E : Graph V) (a b : V) : Prop where
  diff : a≠b
  simple : ∀ x, ¬E x x
  symm : ∀ x y, E x y ↔ E y x
  link : E a b
  all : ∀ x, x≠a → x≠b → Leaves E a b x ∨ Leaves E b a x

namespace Double
variable {E : Graph V} {a b x : V} {p q : SetOf V}

def At (E : Graph V) (a b : V) (p : SetOf V) :=
  p a ∧ ¬p b ∧ ∀ x, p x → x=a ∨ Leaves E a b x

def rest (E : Graph V) (a b : V) (p : SetOf V) (x : V) :=
  Leaves E a b x ∧ ¬p x

theorem flip (t : Double E a b) : Double E b a :=
  ⟨Ne.symm t.diff,t.simple,t.symm,(t.symm a b).mp t.link,
    fun x u v => (t.all x v u).symm⟩

theorem start (t : Double E a b) : At E a b (single a) :=
  ⟨rfl,Ne.symm t.diff,fun _ h => .inl h⟩

theorem separate (t : Double E a b) (l : Leaves E a b x) : ¬Leaves E b a x := by
  intro u
  exact t.diff ((u.2.2 a).mp ((l.2.2 a).mpr rfl))

theorem expose (t : Double E a b) (s : At E a b p) :
    E.Ready p b := ⟨s.2.1,a,s.1,(t.symm _ _).mp t.link⟩

theorem direct (t : Double E a b) (s : At E a b p) (h : rest E a b p x) :
    E.Free p x := by
  refine ⟨⟨h.2,a,s.1,(h.1.2.2 a).mpr rfl⟩,?_⟩
  intro y l u
  have e := (h.1.2.2 y).mp ((t.symm _ _).mp l)
  exact u.1 (e ▸ s.1)

theorem covered (t : Double E a b) (s : At E a b p) :
    E.Hidden p=Leaves E b a := by
  funext v
  apply propext
  constructor
  · intro h
    have e : v≠a := by rintro rfl; exact h.1 s.1
    have f : v≠b := by rintro rfl; exact disjoint (t.expose s) h
    exact (t.all v e f).resolve_left
      (fun l => h.2 ⟨a,s.1,(l.2.2 a).mpr rfl⟩)
  · intro h
    constructor
    · intro r
      rcases s.2.2 _ r with u|u
      · exact h.2.1 u
      · exact t.separate u h
    · rintro ⟨y,l,u⟩
      exact s.2.1 (((h.2.2 _).mp u) ▸ l)

theorem choices (t : Double E a b) (s : At E a b p) (u : E.Ready p x) :
    x=b ∨ rest E a b p x := by
  by_cases h : x=b
  · exact .inl h
  · have v : x≠a := by rintro rfl; exact u.1 s.1
    have z := disjoint u
    rw [t.covered s] at z
    exact .inr ⟨(t.all _ v h).resolve_right z,u.1⟩

theorem one_away (t : Double E a b) (s : At E a b p) :
    E.Near p := by
  intro x h
  rw [t.covered s] at h
  exact ⟨b,t.expose s,(h.2.2 _).mpr rfl⟩

variable [Covered V]

theorem count (t : Double E a b) (s : At E a b p) :
    left p=size (rest E a b p)+1+size (Leaves E b a) := by
  have f : left p=size (E.Ready p)+size (E.Hidden p) :=
    add (fun _ h => disjoint h)
      (fun _ => ⟨fun h => ready_or_hidden h,fun h => h.elim And.left And.left⟩)
  have e : E.Ready p=fun v => rest E a b p v ∨ v=b := by
    funext v
    apply propext
    constructor
    · exact fun h => (t.choices s h).symm
    · rintro (l|rfl)
      · exact (t.direct s l).1
      · exact t.expose s
  rw [f,t.covered s,e,plus b (fun u => u.1.2.1 rfl)]

theorem formula (t : Double E a b) (s : At E a b p) :
    E.score p=if size (rest E a b p)<size (Leaves E b a) then size (rest E a b p)
      else size (rest E a b p)+1+size (Leaves E b a) := by
  have subr : sub (rest E a b p) (E.Free p) := fun _ u => t.direct s u
  split
  · next l =>
    apply quiet _ _ _ subr
    intro q m bad
    have u : q b := by
      apply byContradiction
      intro v
      exact bad (fun x e => (t.choices s (m.2.2 _ e.1 e.2)).resolve_left
        (fun z => v (z ▸ e.1)))
    apply Nat.lt_of_lt_of_le l
    apply close
    intro x h
    have v : E.Hidden p x := (t.covered s).symm ▸ h
    refine ⟨⟨untouched m v,b,u,(h.2.2 _).mpr rfl⟩,?_⟩
    intro y j d
    exact d.1 (((h.2.2 _).mp ((t.symm _ _).mp j)) ▸ u)
  · next l =>
    rw [←t.count s]
    apply full _ _ (t.one_away s)
    rw [t.covered s]
    exact Nat.le_trans (Nat.le_of_not_gt l) (monotone subr)

end Double
end
end StoneValues
