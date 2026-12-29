import Packing
import Play

/-! A finite game with an extra Nim pile. Number the positions from 0
to k so every ordinary edge goes to a lower index. A joint edge permits
any reduction of the pile on that same turn. -/
namespace Spokes
open StarKayles (Mex)

structure Rules where
  edge : Nat → Nat → Prop
  joint : Nat → Nat → Prop

abbrev Values := Nat → Nat → Nat

def reach (R : Rules) (g : Values) (i s z : Nat) : Prop :=
  (∃ t, t<s ∧ g i t=z) ∨
  ∃ j t, j<i ∧ R.edge i j ∧ (t=s ∨ (R.joint i j ∧ t<s)) ∧ g j t=z

def Good (R : Rules) (g : Values) (k : Nat) : Prop :=
  ∀ i, i≤k → ∀ s, Mex (reach R g i s) (g i s)

variable {R : Rules} {g : Values} {i k s t : Nat}

theorem distinct (h : Good R g k) (hi : i≤k) (e : g i t=g i s) : t=s := by
  by_cases a : t<s
  · exact False.elim ((h i hi s).1 (.inl ⟨t,a,e⟩))
  by_cases b : s<t
  · exact False.elim ((h i hi t).1 (.inl ⟨s,b,e.symm⟩))
  omega

theorem upper (h : Good R g k) (hi : i≤k) (s : Nat) : g i s≤s+i := by
  induction len : i+s using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    by_cases a : g i s≤s+i
    · exact a
    rcases (h i hi s).2 (s+i) (by omega) with ⟨t,b,e⟩|⟨j,t,b,_,c,e⟩
    · have := ih (i+t) (by omega) hi t rfl
      omega
    · have := ih (j+t) (by omega) (by omega : j≤k) t rfl
      omega

/-- For an earlier pile size that gave a larger value, a strictly
smaller position had to block the current value that turn. It could
not be a joint edge, since that would still block the value now. -/
theorem obstruction (h : Good R g k) (hi : i≤k) (ht : t<s)
    (gt : g i s<g i t) :
    ∃ j, j<i ∧ R.edge i j ∧ ¬R.joint i j ∧ g j t=g i s := by
  rcases (h i hi t).2 _ gt with ⟨u,a,e⟩|⟨j,u,b,d,c,e⟩
  · have := distinct h hi e
    omega
  · rcases c with rfl|⟨v,l⟩
    · refine ⟨j,b,d,?_,e⟩
      exact fun v => (h i hi s).1 (.inr ⟨j,_,b,d,.inr ⟨v,ht⟩,e⟩)
    · exact False.elim ((h i hi s).1 (.inr ⟨j,_,b,d,.inr ⟨v,by omega⟩,e⟩))

/-- A numbering of the distinct ordinary-only followers. -/
def Labels (R : Rules) (i d : Nat) (id : Nat → Nat) : Prop :=
  (∀ j, j<i → R.edge i j → ¬R.joint i j → id j<d) ∧
  ∀ j, j<i → R.edge i j → ¬R.joint i j →
    ∀ l, l<i → R.edge i l → ¬R.joint i l → id j=id l → j=l

theorem low_by_degree {d : Nat} {id : Nat → Nat} (h : Good R g k)
    (hi : i≤k) (n : Labels R i d id) (s : Nat) : s≤g i s+d := by
  classical
  let slot (t z : Nat) : Prop :=
    (g i t<g i s ∧ z=g i t) ∨
    ∃ j, j<i ∧ R.edge i j ∧ ¬R.joint i j ∧ g j t=g i s ∧ z=g i s+id j
  have assign (t : Nat) : ∃ z, t<s → slot t z := by
    by_cases ht : t<s
    · by_cases a : g i t<g i s
      · exact ⟨_,fun _ => .inl ⟨a,rfl⟩⟩
      have ne : g i t≠g i s := fun e => Nat.ne_of_lt ht (distinct h hi e)
      obtain ⟨j,b,c,d,e⟩ := obstruction h hi ht (by omega)
      exact ⟨_,fun _ => .inr ⟨j,b,c,d,e,rfl⟩⟩
    · exact ⟨0,fun l => False.elim (ht l)⟩
  let f := fun t => Classical.choose (assign t)
  have hf (t : Nat) (a : t<s) : slot t (f t) := Classical.choose_spec (assign t) a
  apply count f
  · intro t a
    rcases hf t a with ⟨u,v⟩|⟨j,b,c,e,_,v⟩
    · omega
    · have := n.1 _ b c e
      omega
  · intro t a u b same
    rcases hf t a with ⟨x,y⟩|⟨j,jl,je,jn,jg,jf⟩ <;>
      rcases hf u b with ⟨l,m⟩|⟨q,ql,qe,qn,qg,qf⟩
    · exact distinct h hi (by omega)
    · omega
    · omega
    · have e := n.2 _ jl je jn _ ql qe qn (by omega)
      subst q
      exact distinct h (by omega : j≤k) (jg.trans qg.symm)

theorem lower (h : Good R g k) (hi : i≤k) (s : Nat) : s≤g i s+i :=
  low_by_degree (id:=fun j => j) h hi
    ⟨fun _ hj _ _ => hj,fun _ _ _ _ _ _ _ _ e => e⟩ s

end Spokes
