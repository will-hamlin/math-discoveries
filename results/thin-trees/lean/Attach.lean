import Twice
import Moves

/-! Attach a chain by one edge to an already marked vertex. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {V : Type} {k : Nat} {E : Graph V} {u : V}
variable {p q : SetOf V} {a b : Nat}

/-- Index zero is the remote tip. The vertex k-1 touches the old hub. -/
def appendArm (E : Graph V) (u : V) (k : Nat) : Graph (Sum V (Fin k))
  | .inl v,.inl w => E v w
  | .inl v,.inr j | .inr j,.inl v => v=u ∧ j.val+1=k
  | .inr i,.inr j => i.val+1=j.val ∨ j.val+1=i.val

def marked (p : SetOf V) (k a : Nat) : SetOf (Sum V (Fin k))
  | .inl v => p v
  | .inr i => a≤i.val

theorem inside_ready (h : p u) (x : V) :
    (appendArm E u k).Ready (marked p k a) (.inl x) ↔ E.Ready p x := by
  constructor
  · rintro ⟨d,(y|i),t,l⟩
    · exact ⟨d,y,t,l⟩
    · have e : x=u := l.1
      subst x; exact (d h).elim
  · rintro ⟨d,y,t,l⟩
    exact ⟨d,.inl y,t,l⟩

theorem tip_ready (h : p u) (v : a≤k) (i : Fin k) :
    (appendArm E u k).Ready (marked p k a) (.inr i) ↔ i.val+1=a := by
  constructor
  · rintro ⟨d,(y|j),t,l⟩
    · change ¬a≤i.val at d
      change y=u ∧ i.val+1=k at l
      omega
    · change ¬a≤i.val at d
      change a≤j.val at t
      change i.val+1=j.val ∨ j.val+1=i.val at l
      omega
  · intro e
    refine ⟨show ¬a≤i.val by omega,?_⟩
    by_cases z : a=k
    · exact ⟨.inl u,h,rfl,e.trans z⟩
    · exact ⟨.inr ⟨a,by omega⟩,Nat.le_refl _,Or.inl e⟩

theorem initial_arm (k : Nat) (u : V) :
    marked (single u) k k=single (.inl u) := by
  funext x
  cases x with
  | inl v => simp [marked,single]
  | inr i => simp [marked,single,Nat.not_le.mpr i.isLt]

instance sumCover [Covered V] (k : Nat) : Covered (Sum V (Fin k)) where
  nodes := (Covered.nodes (V:=V)).map Sum.inl ++ (List.finRange k).map Sum.inr
  all x := by cases x <;> simp [Covered.all]

def arena [Covered V] (E : Graph V) : Arena (SetOf V) where
  move := E.Move
  height := left
  down := lowers

theorem prior [Covered V] (E : Graph V) (p : SetOf V) :
    (arena E).number p=E.score p := by
  induction eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have a : (arena E).offers p=E.Reach p := by
      funext z; apply propext
      constructor
      · rintro ⟨q,m,e⟩
        exact ⟨q,m,(ih _ (eq ▸ lowers (E:=E) m) q rfl).symm.trans e⟩
      · rintro ⟨q,m,e⟩
        exact ⟨q,m,(ih _ (eq ▸ lowers m) q rfl).trans e⟩
    have v := ((arena E).rating p).1
    rw [a] at v
    exact v.unique (rule _ _)

end
end StoneValues.Thin
