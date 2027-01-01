import Runs

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}
variable {p i z : Int}

def tailBound (p : Int) : Int := if p=6 then 38 else if p=7 then 32 else 22

theorem pair_loss (h : 6 ≤ p) (c : r.c = 1) (hi : tailBound p ≤ z) :
    ¬r.Team (Pair p i j) (start z.toNat) 0 := by
  unfold tailBound at hi
  by_cases b : ∃ u, Pair p i j u ∧ Pair p i j (u+1)
  · obtain ⟨u,a,b⟩ := b
    have ap := adjacent h a b
    obtain ⟨s,l,v,g,r₁⟩ := consecutive_schedule h a b
    intro w
    by_cases e : p = 6
    · subst p
      exact three_fours c ap w l (by omega) g (later_gap g) (later_gap (later_gap g))
    by_cases f : p = 7
    · subst p
      exact two_fives c ap w l (by omega) g (later_gap g)
    by_cases m : 8 ≤ s
    · exact six_run c ap w (by decide : (0 : Int) ≤ 0) (by omega) (r₁ m)
    exact six_run c ap w l (by omega) (g.subset (Int.le_refl _) (by omega))
  · exact separated_loss h c (fun u a v => b ⟨u,a,v⟩) (by split at hi <;> grind)

theorem complement_team {n : Nat} (x : Budget a n) (f : ¬r.Team owns a s) :
    r.Team (fun i => ¬owns i) a s := by
  induction n generalizing a s with
  | zero =>
    have none : ∀ m, ¬r.Enabled a m := fun _ e => Nat.lt_irrefl _ (x.drop e).1
    exact .done none (fun w => f (.done none w))
  | succ n ih =>
    by_cases l : ∃ m, r.Enabled a m
    · by_cases k : owns s
      · apply Team.wait (fun b => b k) l
        intro m e
        exact ih (x.drop e).2 (fun w => f (.take k m e w))
      · by_cases t : ∃ m, r.Enabled a m ∧ ¬r.Team owns (r.step a m) (s+1)
        · obtain ⟨m,e,b⟩ := t
          exact .take k m e (ih (x.drop e).2 b)
        · apply False.elim
          apply f
          apply Team.wait k l
          intro m e
          exact Classical.byContradiction (fun b => t ⟨m,e,b⟩)
    · have none : ∀ m, ¬r.Enabled a m := fun m e => l ⟨m,e⟩
      exact .done none (fun w => f (.done none w))

theorem majority_tail (h : 6 ≤ p) (c : r.c = 1) (n : Nat) (hi : tailBound p ≤ (n : Int))
    (i j : Int) : r.Team (fun s => ¬Pair p i j s) (start n) 0 := by
  apply complement_team (start_budget n)
  simpa using pair_loss (i := i) (j := j) h c hi

end Longest.Rules
