import Team

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

/-- Two copies of a play starting d turns apart cannot both be
guaranteed victories for the same team if its turn sets are disjoint. -/
def Apart (owns : Int → Prop) (d : Int) := ∀ i, owns i → ¬owns (i+d)

def Gap (owns : Int → Prop) (s h : Int) := ∀ i, s ≤ i → i < s+h → ¬owns i

theorem disjoint_plays (ap : Apart owns d) (f : r.Team owns a s)
    (g : r.Team owns a (s+d)) : False := by
  induction f with
  | @done a s none win =>
    generalize e : s+d = i at g
    cases g with
    | done _ won =>
      rw [show i-1=s-1+d by omega] at won
      exact ap _ win won
    | take _ m l => exact none m l
    | wait _ live => obtain ⟨m,l⟩ := live;exact none m l
  | @take a s me m e _ ih =>
    apply ih
    rw [show s+1+d=s+d+1 by omega]
    exact g.opponent (ap _ me) e rfl
  | @wait a s _ live _ ih =>
    generalize eq : s+d = i at g
    cases g with
    | done none => obtain ⟨m,e⟩ := live;exact none m e
    | take _ m e w =>
      apply ih m e
      rwa [show s+1+d=i+1 by omega]
    | wait _ _ all =>
      obtain ⟨m,e⟩ := live
      apply ih m e
      rw [show s+1+d=i+1 by omega]
      exact all m e

theorem Gap.subset (g : Gap owns s h) (l : s ≤ u) (hi : u+v ≤ s+h) :
    Gap owns u v := by
  intro i a b
  exact g i (by omega) (by omega)

theorem separate (lo : 0 < t) (l : q < t) (n : 0 ≤ q)
    (a : q < u) (b : u < q+t) : u%t ≠ q := by
  intro e
  have x := Int.sub_emod u q t
  rw [e,Int.emod_eq_of_lt n l,Int.sub_self,Int.zero_emod,
    Int.emod_eq_of_lt (by omega) (by omega)] at x
  omega

end Longest.Rules
