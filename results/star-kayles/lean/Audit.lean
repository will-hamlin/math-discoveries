import Least
import FiftyEight
import Rows

/-! The star game outcomes, finite-value periodicity and the relation
between boundedness and eventual periodicity. -/
namespace StarKayles
open Board

theorem every_star (s n : Nat) : Loss (star s n) ↔ exception s n :=
  solve complete s n

theorem only_six (s : Nat) : (∀ b, ∃ n, b≤n ∧ Loss (star s n)) ↔ s=6 :=
  infinite complete s

theorem six_period {a p : Nat} (hp : 0<p) :
    (∀ n, a≤n → (Loss (star 6 (n+p)) ↔ Loss (star 6 n))) ↔ 59≤a ∧ p%12=0 :=
  exact_six complete hp

theorem at_58 (b : Board) :
    (Move (star 6 58) b ∧ Loss b) ↔ b=pair (star 4 0) (star 0 57) :=
  only_move complete b

theorem sequence :
    Loss (star 6 34) ∧ Loss (star 6 46) ∧ ¬Loss (star 6 58) ∧
    ∀ k, Loss (star 6 (70+12*k)) :=
  puzzle complete

theorem start_large {s : Nat} (h : 8≤s) (j : Nat) :
    ∃ b, Move (star s (j+1)) b ∧ Loss b :=
  balance complete h j

theorem small_full {s : Nat} (h : s≤7) : Repeat grundy s 286 12 := by
  intro i hi
  rw [table_unique complete h,table_unique complete h,after s i hi]

theorem exact_rows {s a p : Nat} (hs : s≤7) (hp : 0<p) :
    Repeat grundy s a p ↔ onset s≤a ∧ p%12=0 :=
  least_full complete hs hp

theorem occurrences (k v : Nat) :
    ∃ a p, 0<p ∧ p%12=0 ∧
      ∀ n, a≤n → ∀ s, s≤k → (grundy s n=v ↔ grundy s (n+p)=v) :=
  fixed_value complete k v

theorem remaining (s : Nat) :
    (∃ b, ∀ n, grundy s n≤b) ↔
    (∃ a p, 0<p ∧ p%12=0 ∧ Repeat grundy s a p) :=
  bounded_iff complete s

#print axioms actual_loss
#print axioms complete
#print axioms every_star
#print axioms unique_spokes
#print axioms only_six
#print axioms six_period
#print axioms at_58
#print axioms fifteen
#print axioms count
#print axioms sequence
#print axioms start_large
#print axioms small_full
#print axioms exact_rows
#print axioms occurrences
#print axioms remaining
#print axioms Fixed.truncated
#print axioms Fixed.winners

end StarKayles
