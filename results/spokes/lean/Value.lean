import Strip
import Grundy

/-! Existence and uniqueness of the mex table, and its interpretation
for the normal-play compound. -/
namespace Spokes
open StarKayles (Mex some_mex unique_mex)

theorem bounded_list (f : Nat → Nat) (n : Nat) : ∃ m, ∀ t, t≤n → f t<m := by
  induction n with
  | zero =>
    refine ⟨f 0+1,fun t h => ?_⟩
    rw [show t=0 by omega]
    omega
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+f (n+1)+1,fun t l => ?_⟩
    by_cases e : t=n+1
    · subst t; omega
    have := h t (by omega)
    omega

theorem next (R : Rules) (g : Values) (i s : Nat) :
    ∃ x, Mex (reach R g i s) x := by
  have row := fun j => bounded_list (g j) s
  let B := fun j => Classical.choose (row j)
  have b (j t : Nat) (h : t≤s) : g j t<B j := Classical.choose_spec (row j) t h
  obtain ⟨M,m⟩ := bounded_list B i
  apply some_mex (u:=M)
  rintro (⟨t,h,e⟩|⟨j,t,l,_,d,e⟩)
  · have := b i t (by omega)
    have := m i (by omega)
    omega
  · have := b j t (by omega)
    have := m j (by omega)
    omega

def prefixTable (a : Nat) (f : ∀ i s : Nat, i+s<a → Nat) : Values :=
  fun i s => if h : i+s<a then f i s h else 0

noncomputable def compute (R : Rules) (i s : Nat) (f : ∀ j t : Nat, j+t<i+s → Nat) :=
  Classical.choose (next R (prefixTable (i+s) f) i s)

noncomputable def value (R : Rules) (i s : Nat) : Nat :=
  compute R i s (fun j t _ => value R j t)
termination_by i+s
decreasing_by assumption

theorem agree {R : Rules} {f g : Values} {i s : Nat}
    (eq : ∀ j, j≤i → ∀ t, j+t<i+s → f j t=g j t) :
    reach R f i s=reach R g i s := by
  have lift {f g : Values} (h : ∀ j, j≤i → ∀ t, j+t<i+s → f j t=g j t)
      (z) (u : reach R f i s z) : reach R g i s z := by
    rcases u with ⟨t,l,rfl⟩|⟨j,t,l,e,d,rfl⟩
    · exact .inl ⟨t,l,(h i (by omega) t (by omega)).symm⟩
    exact .inr ⟨j,t,l,e,d,(h j (by omega) t (by omega)).symm⟩
  exact funext (fun z => propext ⟨lift eq z,lift (fun j u t l => (eq j u t l).symm) z⟩)

theorem correct (R : Rules) (k : Nat) : Good R (value R) k := by
  intro i _ s
  have e : reach R (prefixTable (i+s) (fun j t _ => value R j t)) i s =
        reach R (value R) i s :=
    agree (fun j _ t h => by simp [prefixTable,h])
  rw [←e]
  conv => rhs; rw [value,compute]
  exact Classical.choose_spec _

theorem unique {R : Rules} {g : Values} {k : Nat} (h : Good R g k)
    {i : Nat} (hi : i≤k) (s : Nat) : g i s=value R i s := by
  induction len : i+s using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    have e : reach R g i s=reach R (value R) i s :=
      agree (fun j hj t l => ih _ (by omega) (by omega : j≤k) t rfl)
    have u := h i hi s
    rw [e] at u
    exact unique_mex u (correct R k i hi s)

theorem every_game (R : Rules) (k : Nat) :
    ∃ a p, 0<p ∧ a+p≤k+2^((k+1)*(2*k)) ∧
      ∀ s, a≤s → ∀ i, i≤k → value R i (s+p)=value R i s+p :=
  additive (correct R k)

end Spokes
