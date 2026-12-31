import Puzzle
import Answer
namespace Six

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def bit (a q m c g : Nat) : Bool :=
  Tail.data.testBit ((((a*16+q-1)*4+m)*3+c)*5+g)

private theorem different :
    ∀ a : Fin 9, ∀ q : Fin 17, ∀ m : Fin 4, ∀ g : Fin 5, 0 < q.val →
      (bit a.val q.val m.val 0 g.val ≠ bit a.val q.val m.val 2 g.val ↔
        a.val=7 ∧ q.val=14 ∧ m.val=0 ∧ g.val=1) := by decide +kernel

theorem exception (a b c d h : Nat) (sa : a ≤ 8) (sq : 2*a+b-d ≤ 16) :
    (¬ (losing (board a b c d h) ↔ losing (board a b (c+2) d h))) ↔
       a=7 ∧ b=0 ∧ c=0 ∧ d=0 ∧ h=3 := by
  by_cases r : rem3 a b d h = 2
  · by_cases pos : c > 0
    · have eq := (repeat_center a b c d h 1 sa sq r pos).symm
      exact iff_of_false (fun u => u eq) (by omega)
    have zero : c = 0 := by omega
    subst c
    rw [Tail.formula _ _ _ _ _ sa sq r, Tail.formula _ _ _ _ _ sa sq r]
    by_cases q : 0 < 2*a+b-d
    · have low : Tail.low (min b d) < 4 := by unfold Tail.low; split <;> omega
      have test := different ⟨a,by omega⟩ ⟨2*a+b-d,by omega⟩ ⟨_,low⟩
        ⟨min ((h+2)/3) 4,by omega⟩ q
      have eq : Tail.low (min b d)=0 ↔ b=0 ∨ d=0 := by
        unfold Tail.low; split <;> omega
      have rem := r
      unfold rem3 at rem
      simp only [Tail.label,if_neg (show 2*a+b-d ≠ 0 by omega), ←Bool.eq_iff_iff]
      refine test.trans ?_
      simp only [eq, true_and]
      omega
    · have hz : 2*a+b-d=0 := by omega
      simp only [Tail.label,hz,if_true]
      exact iff_of_false (fun u => u trivial) (by omega)
  · rw [formula _ _ _ _ _ r,formula _ _ _ _ _ r,increment]
    unfold rem3 at r
    exact iff_of_false (fun u => u Iff.rfl) (by omega)

def normalized (x : Board) : Board :=
  ⟨0,x.a-x.w,x.b-x.w,x.c-x.w,x.d-x.w,x.e-x.w⟩

theorem exceptional_region (x : Board) (s : sorted x)
    (ha : x.a-x.w ≤ 8) (hq : 2*(x.a-x.w)+(x.b-x.a)-(x.d-x.c) ≤ 16) :
    (¬ (losing x ↔ losing (shift x))) ↔ normalized x = ⟨0,7,7,7,7,10⟩ := by
  have e : x = raised x.w (board (x.a-x.w) (x.b-x.a) (x.c-x.b) (x.d-x.c) (x.e-x.d)) := by
    cases x
    simp only [board,raised,sorted,Board.mk.injEq] at *
    repeat' first | constructor | rfl | omega
  have f : shift x = raised x.w (board (x.a-x.w) (x.b-x.a) (x.c-x.b+2) (x.d-x.c) (x.e-x.d)) := by
    simp only [board,raised,sorted,shift,Board.mk.injEq] at *
    repeat' first | constructor | rfl | omega
  rw [show losing x ↔ _ from (iff_of_eq (congrArg losing e)).trans (raise_all _ _),
    f, raise_all, exception _ _ _ _ _ ha hq]
  simp only [normalized,Board.mk.injEq,sorted,true_and] at *
  omega

/-- At the first possible total there is a unique sorted example. -/
theorem minimal (x : Board) (s : sorted x) (cap : total x ≤ 6*x.w+38) :
    (¬ (losing x ↔ losing (shift x))) ↔
      x = ⟨x.w,x.w+7,x.w+7,x.w+7,x.w+7,x.w+10⟩ := by
  unfold total at cap
  have sx := s
  unfold sorted at sx
  rw [exceptional_region x s (by omega) (by omega)]
  cases x
  simp only [normalized,Board.mk.injEq,true_and] at *
  omega

end Six
