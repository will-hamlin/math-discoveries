import Puzzle
import Classify
import Seam70
import Seam10
import Seam14
import Seam20
import Seam30
import Seam40
import Seam41
import Seam50
import Seam60

/-! Unconditional statements about the three-row cylinder. -/
namespace Circular

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem checked : Kernel (Cylinder.yes 0) :=
  certified ⟨reject_one,sink_one⟩ {
    s70 := ⟨Seam70.book, Seam70.verified, Seam70.base⟩
    s10 := ⟨Seam10.book, Seam10.verified, Seam10.base⟩
    s14 := ⟨Seam14.book, Seam14.verified, Seam14.base⟩
    s20 := ⟨Seam20.book, Seam20.verified, Seam20.base⟩
    s30 := ⟨Seam30.book, Seam30.verified, Seam30.base⟩
    s40 := ⟨Seam40.book, Seam40.verified, Seam40.base⟩
    s41 := ⟨Seam41.book, Seam41.verified, Seam41.base⟩
    s50 := ⟨Seam50.book, Seam50.verified, Seam50.base⟩
    s60 := ⟨Seam60.book, Seam60.verified, Seam60.base⟩ }

theorem every_position {xs ys : List Nat} (h : Valid (ys ++ xs)) :
    (Loss (xs ++ ys) ↔ Cylinder.yes 0 (ys ++ xs)) ∧
    (∀ zs, Turn (ys ++ xs) zs → (Loss zs ↔ Cylinder.yes 0 zs)) :=
  strategy checked h

theorem all_starts (l r t : Nat) (hr : r < 3) :
    Loss (single l r t) ↔ startRule (l+1+t) r :=
  opening checked l r t hr

theorem who_wins {n : Nat} (hn : 0 < n) : First n ↔ winRule n :=
  winner checked hn

theorem period {p c : Nat} (hp : 0 < p) (hc : 0 < c) :
    (∀ n, c ≤ n → (First (n+p) ↔ First n)) ↔ 20 ≤ c ∧ p%3=0 :=
  exact_onset checked hp hc

theorem all_replies {r t : Nat} (hr : r < 3) (ht : 22 ≤ t) (ys : List Nat) :
    (Turn (atCut r (t+2)) ys ∧ Loss ys) ↔
      ∃ a b c, legal (2^r) a b c ∧ response (t+3) r a b c ∧ ys = after t a b c :=
  winning_reply checked hr ht ys

theorem two_boards (ys : List Nat) :
    ((Turn (atCut 0 23) ys ∧ Loss ys) ↔ ys = after 21 1 1 1) ∧
    ((Turn (atCut 0 26) ys ∧ Loss ys) ↔ ys = after 24 3 1 1) :=
  puzzle checked ys

#print axioms rules
#print axioms Valid.grow
#print axioms loss_rotate
#print axioms checked
#print axioms every_position
#print axioms all_starts
#print axioms who_wins
#print axioms period
#print axioms all_replies
#print axioms two_boards

end Circular
