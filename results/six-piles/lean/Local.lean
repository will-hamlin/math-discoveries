import Shrink
import Box
import Carry

namespace Six

theorem local_rule (a b c d h : Nat) : check a b c d h = true := by
  induction eq : a+b+c+d+h using Nat.strongRecOn generalizing a b c d h with
  | ind n ih =>
    have use {A B C D H : Nat} (r : Same a b c d h A B C D H) (lt : A+B+C+D+H < n) :
        check a b c d h = true :=
      (carry r).trans (ih _ lt A B C D H rfl)
    by_cases h0 : c ≥ 3
    · exact use (third h0) (by omega)
    by_cases h1 : b ≥ 3 ∧ d ≥ 3
    · exact use (parallel h1) (by omega)
    by_cases h2 : 3 ≤ a ∧ 3 ≤ b ∧ d+13 ≤ 2*a+b
    · exact use (front h2) (by omega)
    by_cases h3 : 12 ≤ a ∧ b ≤ 2 ∧ d ≥ 5
    · exact use (balance h3) (by omega)
    by_cases h4 : 12 ≤ a ∧ b ≤ 2 ∧ d ≤ 4
    · exact use (first h4) (by omega)
    by_cases h5 : 2*a+b+10 ≤ d
    · exact use (fourth h5) (by omega)
    by_cases h6 : a ≤ 2 ∧ b ≥ 21 ∧ d ≤ 2 ∧ 8 ≤ h
    · exact use (back h6) (by omega)
    by_cases h7 : a ≤ 2 ∧ b ≥ 33 ∧ d ≤ 2 ∧ h ≤ 7
    · exact use (second h7) (by omega)
    by_cases h8 : h ≥ 8 ∧ b+16 ≤ a+d+2*h
    · exact use (last h8) (by omega)
    apply box <;> omega

end Six
