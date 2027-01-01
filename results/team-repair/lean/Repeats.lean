import Schedule

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

/-- The result of repeating a move m times. -/
def repeatMove (r : Rules) (a : Board) (e : Move) (m : Int) : Board :=
  fun i => a i + m*r.change e i

theorem rep_add (r : Rules) (a : Board) (e : Move) (h j : Int) :
    r.repeatMove (r.repeatMove a e h) e j = r.repeatMove a e (h+j) := by
  funext i
  simp only [repeatMove,Int.add_mul]
  omega

theorem rep_step (r : Rules) (a : Board) (e : Move) (m : Int) :
    r.repeatMove (r.step a e) e m = r.repeatMove a e (m+1) := by
  funext i
  simp only [repeatMove,step,Int.add_mul,Int.one_mul]
  omega

theorem rep_zero (r : Rules) (a : Board) (e : Move) : r.repeatMove a e 0 = a := by
  funext i;simp [repeatMove]

theorem fold_moves {e : Move} (n : Nat) (g : Gap owns s n)
    (u : r.Team owns a s) (x : Good a) (en : e ≠ combine 0)
    (supply : ∀ i, (n : Int)*r.need e i ≤ a i) :
    r.Team owns (r.repeatMove a e n) (s+n) ∧ Good (r.repeatMove a e n) := by
  induction n generalizing a s with
  | zero => simpa [rep_zero] using And.intro u x
  | succ n ih =>
    have legal : r.Enabled a e := by
      refine ⟨en,fun i => ?_⟩
      have v := Int.mul_nonneg (show (0 : Int) ≤ n by omega) (r.need_nonneg e i)
      have p := supply i
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at p
      omega
    have w := u.opponent (g _ (Int.le_refl _) (by omega)) legal rfl
    have e₁ := ih (g.subset (by omega) (by omega)) w legal.after (by
      intro i
      have t := supply i
      have := r.give_nonneg e i
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at t
      unfold step change
      omega)
    rw [Int.natCast_succ,←rep_step,show s+((n : Int)+1)=s+1+(n : Int) by omega]
    exact e₁

theorem fold_int {e : Move} (l : 0 ≤ m) (g : Gap owns s m)
    (u : r.Team owns a s) (x : Good a) (en : e ≠ combine 0)
    (supply : ∀ i, m*r.need e i ≤ a i) :
    r.Team owns (r.repeatMove a e m) (s+m) ∧ Good (r.repeatMove a e m) := by
  have eq : (m.toNat : Int) = m := by omega
  have v := fold_moves m.toNat (by rwa [eq]) u x en (by rwa [eq])
  rwa [eq] at v

theorem fold_split {i : Nat} (l : 0 ≤ m) (g : Gap owns s m)
    (u : r.Team owns a s) (x : Good a) (supply : m*r.base ≤ a i) :
    r.Team owns (r.repeatMove a (split i) m) (s+m) ∧ Good (r.repeatMove a (split i) m) := by
  apply fold_int l g u x (by simp)
  intro j
  simp only [need]
  split
  · next h => subst j;exact supply
  · rw [Int.mul_zero];exact x j

theorem fold_first (l : 0 ≤ m) (g : Gap owns s m)
    (u : r.Team owns a s) (x : Good a) (p : m*r.base ≤ a 0) (q : m*r.c ≤ a 1) :
    r.Team owns (r.repeatMove a (combine 1) m) (s+m) ∧
      Good (r.repeatMove a (combine 1) m) := by
  apply fold_int l g u x (by simp)
  intro j
  by_cases h : j=0
  · subst j
    have w : r.need (combine 1) 0 ≤ r.base := by
      have := r.hk
      unfold need window base;grind
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left w l) p
  by_cases h₂ : j=1
  · subst j;simpa [need,window] using q
  rw [show r.need (combine 1) j = 0 by unfold need window;grind,Int.mul_zero]
  exact x j

end Longest.Rules
