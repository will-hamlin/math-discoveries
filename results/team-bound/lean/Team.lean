import Rows

namespace Longest.Rules
open Move
/-- Absolute turn numbers begin at zero. The predicate 'owns' specifies
the turns on which one alliance moves. -/
inductive Team (r : Rules) (owns : Int → Prop) : Board → Int → Prop where
  | done {a s} (none : ∀ m, ¬r.Enabled a m) (won : owns (s-1)) : Team r owns a s
  | take {a s} (me : owns s) (m) (e : r.Enabled a m)
      (u : Team r owns (r.step a m) (s+1)) : Team r owns a s
  | wait {a s} (other : ¬owns s) (live : ∃ m, r.Enabled a m)
      (all : ∀ m, r.Enabled a m → Team r owns (r.step a m) (s+1)) : Team r owns a s

def club (t d q s : Int) : Prop := (s/d)%t = q

variable {r : Rules} {owns : Int → Prop} {s x y : Int} {a b : Board} {m : Move}

theorem Team.opponent (u : r.Team owns a s) (h : ¬owns s)
    (e : r.Enabled a m) (q : r.step a m = b) : r.Team owns b (s+1) := by
  subst b
  cases u with
  | done none => exact False.elim (none m e)
  | take => contradiction
  | wait _ _ all => exact all m e

theorem compulsory (e : r.Enabled a m) (eq : r.step a m = b)
    (one : ∀ n, r.Enabled a n → n=m) :
    r.Team owns a s ↔ r.Team owns b (s+1) := by
  constructor
  · intro u
    cases u with
    | done none => exact False.elim (none m e)
    | take _ n l v => rwa [one n l,eq] at v
    | wait _ _ all => rw [←eq];exact all m e
  · intro u
    by_cases h : owns s
    · exact .take h _ e (eq.symm ▸ u)
    · exact .wait h ⟨_,e⟩ (fun n l => by rwa [one n l,eq])

theorem compulsory_run (m : Nat) (l : (m : Int)*r.base ≤ x) (p₁ : 0 ≤ y)
    (p₂ : y+(m : Int) ≤ r.c) :
    r.Team owns (row x y 0 0) s ↔
      r.Team owns (row (x-(m : Int)*r.base) (y+(m : Int)) 0 0) (s+(m : Int)) := by
  induction m generalizing x y s with
  | zero => simp
  | succ m ih =>
    have v := r.rates
    have paid := Int.mul_nonneg (show (0 : Int) ≤ m by omega) (show 0 ≤ r.base by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at l
    have en : r.Enabled (row x y 0 0) (split 0) := root (by omega) p₁ (by decide) (by decide)
    have all : ∀ n, r.Enabled (row x y 0 0) n → n = split 0 := by
      intro n e
      have low : y < r.c := by omega
      have b := input e
      grind
    rw [compulsory en (step0 _ _ _ _ _) all,
        ih (by omega) (by omega) (by omega)]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,
        show x-r.base-(m : Int)*r.base = x-((m : Int)*r.base+r.base) by omega,
        show y+1+(m : Int) = y+((m : Int)+1) by omega,
        show s+1+(m : Int) = s+((m : Int)+1) by omega]

theorem whole_play {j : Int} (q : 0 ≤ j) (hi : j ≤ r.c)
    (l : j*r.base ≤ x) (h : x < j*r.base + r.pay) :
    r.Team owns (row x 0 0 0) 0 ↔ owns (j-1) := by
  have v := r.rates
  have eq : (j.toNat : Int) = j := by omega
  have t := compulsory_run (r := r) (s := 0) (owns := owns) (x := x)
    j.toNat (by rwa [eq]) (Int.le_refl 0) (by omega)
  rw [eq,Int.zero_add] at t
  rw [t]
  have none : ∀ m, ¬r.Enabled (row (x-j*r.base) j 0 0) m := by
    intro m e
    have a := input e
    grind
  refine ⟨?_,fun u => .done none u⟩
  intro u
  cases u with
  | done _ h => exact h
  | take _ m e => exact False.elim (none m e)
  | wait _ live => obtain ⟨m,e⟩ := live; exact False.elim (none m e)

end Longest.Rules
