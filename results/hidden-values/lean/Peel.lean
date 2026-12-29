import Strategy
import Saturation

/-! Choose any number of bonuses that can all be revealed in one turn. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

/-- Every letter can be crossed out by successively using singleton rows. -/
def Peels (E : Graph V) (p : SetOf V) : Prop :=
  Independent E p ∧ ∀ y, ¬core E p 1 y

theorem future (a : Peels E p) (b : sub p q) : Peels E q := by
  refine ⟨fun x u y v => a.1 x (old b u) y (old b v),?_⟩
  rintro y ⟨s,k,c,t⟩
  exact a.2 y ⟨s,fun z e => old b (k z e),c,t⟩

theorem next (a : Peels E p) (l : sub s (E.Hidden p)) (n : 0<size s) :
    ∃ x y, E.Ready p x ∧ s y ∧ E y x ∧ ∀ z, s z → E z x → z=y := by
  have bad : ¬ Closed E 1 s := by
    intro h
    obtain ⟨y,t⟩ := pos.mp n
    exact a.2 y ⟨s,l,h,t⟩
  unfold Closed at bad
  simp only [not_forall] at bad
  obtain ⟨x,y,v,t,b⟩ := bad
  have h := l _ v
  have f : ¬ p x := fun e => h.2 ⟨x,e,t⟩
  have rd := (ready_or_hidden (E:=E) f).resolve_right (fun u => a.1 _ h _ u t)
  refine ⟨x,y,rd,v,t,?_⟩
  have eq : single y=linked E s x := same_size
    (by rintro i (rfl : i=y); exact ⟨v,t⟩) (by unfold single; rw [unit]; omega)
  exact fun z u w => show single y z from eq.symm ▸ (show linked E s x z from ⟨u,w⟩)

theorem near (a : Peels E p) : E.Near p := by
  intro y h
  obtain ⟨x,z,b,d,l,_⟩ := next a (s:=single y) (by rintro i (rfl : i=y); exact h)
    (pos.mpr ⟨y,rfl⟩)
  change z=y at d
  exact ⟨x,b,d ▸ l⟩

def PossibleSet (E : Graph V) (p s : SetOf V) :=
  sub s (E.Hidden p) ∧ ∀ y, s y → ∃ x, eligible E p s x ∧ E y x

theorem batch (a : Peels E p) (d : Nat) (h : d≤size (E.Hidden p)) :
    ∃ s, PossibleSet E p s ∧ size s=d := by
  induction d with
  | zero => exact ⟨fun _ => False,⟨fun _ b => b.elim,fun _ b => b.elim⟩,zero.mpr (by simp)⟩
  | succ d ih =>
    obtain ⟨s,⟨l,w⟩,b⟩ := ih (by omega)
    let u := fun y => E.Hidden p y ∧ ¬s y
    have len : size (E.Hidden p)=size u+size s := by
      apply add (fun _ e => e.2)
      intro y
      exact ⟨fun t => or_iff_not_imp_right.mpr (fun v => ⟨t,v⟩),fun e => e.elim And.left (l y)⟩
    obtain ⟨x,y,rd,t,k,c⟩ := next a (s:=u) (fun _ h => h.1) (by omega)
    refine ⟨fun z => s z ∨ z=y,⟨?_,?_⟩,by rw [plus y t.2,b]⟩
    · rintro z (e|rfl)
      · exact l _ e
      · exact t.1
    · rintro z (e|rfl)
      · obtain ⟨i,⟨r,f⟩,g⟩ := w z e
        exact ⟨i,⟨r,fun j v => .inl (f j v)⟩,g⟩
      · refine ⟨x,⟨rd,?_⟩,k⟩
        intro j v
        by_cases m : s j
        · exact .inl m
        · exact .inr (c _ ⟨v.1,m⟩ v.2)

theorem left_over (m : E.Move p q) :
    size (E.Hidden p)=size (E.Hidden q)+size (gains E p q) := by
  apply add (fun _ v h => h.2 v)
  intro y
  exact ⟨fun t => or_iff_not_imp_left.mpr (fun v => ⟨t,v⟩),fun e => e.elim (old m.1) And.left⟩

end
end StoneValues.HiddenGame
