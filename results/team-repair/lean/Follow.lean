import Exchange

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

theorem cost (r : Rules) (a : Board) (e : Move) :
    a 0-r.base ≤ r.step a e 0 ∧ a 1-r.base ≤ r.step a e 1 ∧
      (a 1-r.base = r.step a e 1 → e=split 1) := by
  have h := r.rates
  have z := r.give_nonneg e 0
  have y := r.give_nonneg e 1
  unfold step change
  cases e with
  | split i =>
    simp only [need]
    grind
  | combine i =>
    simp only [need,window]
    grind

theorem continue_one (u : r.Team owns a s) (x : Good a) (l : r.base ≤ a 0) :
    ∃ e, r.Enabled a e ∧ r.Team owns (r.step a e) (s+1) := by
  cases u with
  | done none => exact False.elim (none _ (can_split x l))
  | take _ m e q => exact ⟨m,e,q⟩
  | wait _ _ all => exact ⟨split 0,can_split x l,all _ (can_split x l)⟩

theorem follow (n : Nat) (u : r.Team owns a s) (x : Good a)
    (l : (n : Int)*r.base ≤ a 0) :
    ∃ w, r.Team owns w (s+n) ∧ Good w ∧ a 0-(n : Int)*r.base ≤ w 0 ∧
      a 1-(n : Int)*r.base ≤ w 1 ∧
      (a 1-(n : Int)*r.base = w 1 → w = r.repeatMove a (split 1) n) := by
  induction n generalizing a s with
  | zero => refine ⟨a,?_⟩;simpa [rep_zero] using And.intro u x
  | succ n ih =>
    have h := r.rates
    have pos := Int.mul_nonneg (show (0 : Int) ≤ n by omega) (show 0 ≤ r.base by omega)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at l ⊢
    obtain ⟨e,en,next⟩ := continue_one u x (by omega)
    have q := r.cost a e
    obtain ⟨w,t,y,p₁,p₂,eq⟩ := ih next en.after (by omega)
    rw [show s+((n : Int)+1) = s+1+(n : Int) by omega]
    refine ⟨w,t,y,by omega,by omega,?_⟩
    intro f
    have same := q.2.2 (by omega)
    rw [eq (by omega),same,rep_step]

theorem follow_int (n : 0 ≤ m) (u : r.Team owns a s) (x : Good a)
    (l : m*r.base ≤ a 0) :
    ∃ w, r.Team owns w (s+m) ∧ Good w ∧ a 0-m*r.base ≤ w 0 ∧
      a 1-m*r.base ≤ w 1 ∧
      (a 1-m*r.base = w 1 → w = r.repeatMove a (split 1) m) := by
  have e : (m.toNat : Int) = m := by omega
  have f := follow m.toNat u x (by rwa [e])
  rwa [e] at f

end Longest.Rules
