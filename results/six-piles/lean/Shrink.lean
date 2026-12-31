import Ranges

namespace Six
set_option maxHeartbeats 900000

variable {a b c d h : Nat}

theorem third (t : c ≥ 3) :
    Same a b c d h a b (c-2) d h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem parallel (t : b ≥ 3 ∧ d ≥ 3) :
    Same a b c d h a (b-2) c (d-2) h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem front (t : 3 ≤ a ∧ 3 ≤ b ∧ d+13 ≤ 2*a+b) :
    Same a b c d h (a-2) (b-2) c d h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem balance (t : 12 ≤ a ∧ b ≤ 2 ∧ d ≥ 5) :
    Same a b c d h (a-2) b c (d-4) h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem first (t : 12 ≤ a ∧ b ≤ 2 ∧ d ≤ 4) :
    Same a b c d h (a-6) b c d h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem fourth (t : 2*a+b+10 ≤ d) :
    Same a b c d h a b c (d-6) h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem back (t : a ≤ 2 ∧ b ≥ 21 ∧ d ≤ 2 ∧ 8 ≤ h) :
    Same a b c d h a (b-12) c d (h-6) := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem second (t : a ≤ 2 ∧ b ≥ 33 ∧ d ≤ 2 ∧ h ≤ 7) :
    Same a b c d h a (b-12) c d h := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

theorem last (t : h ≥ 8 ∧ b+16 ≤ a+d+2*h) :
    Same a b c d h a b c d (h-6) := by
  constructor <;> (try simp only [rem3,sameQ,sameX,sameZ]) <;> first | trivial | (left; trivial) | omega

end Six
