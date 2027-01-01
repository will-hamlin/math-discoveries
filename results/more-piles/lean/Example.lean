import AllCaps

namespace Caps
open Pass Seven.Clock
set_option maxHeartbeats 1600000

/-- A sharp range in terms of the total, with no order condition. -/
theorem by_total {k : Nat} (hk : 2≤k) (x : Board) (h : x.sum≤3*k+2) :
    (Cold k x ↔ L k x%2=0) ∧ L k x=forecast k x :=
  ⟨cold_iff hk x (small_total h),formula hk x (small_total h)⟩

theorem total_sharp {k : Nat} (hk : 2≤k) :
    let x := List.replicate (3*k+3) 1
    ¬Cold k x ∧ L k x=6 := by
  let x := List.replicate (3*k+3) 1
  change ¬Cold k x ∧ L k x=6
  have u : high x≤1 ∧ x.sum=3*k+3 := unit_row _
  have r := low_ones u.1
  constructor
  · simp only [Cold,B,C,F];omega
  have five (y : Board) (m : move k x y) : L k y=5 := by
    obtain ⟨j,t,l,v⟩ := m
    have d := t.sum
    have f := low_ones (show high y≤1 by omega)
    have q : ¬Cold k y := by simp only [Cold,B,C,F];omega
    obtain ⟨w,⟨a,b,c,e⟩,s,z⟩ := win_child hk y (small_total (by omega)) q
    have g := b.sum
    have p := low_ones (show high w≤1 by omega)
    simp only [Score,B,C,F] at s
    omega
  obtain ⟨y,m,_⟩ := build (k:=k) x 1 0 0 0 (by unfold Can;omega) (by omega) (by omega)
  have f : Rule (fun j => ∃ y, move k x y ∧ L k y=j) 6 := by
    constructor
    · intro _;exact ⟨5,⟨y,m,five y m⟩,rfl⟩
    · rintro _ _ ⟨w,g,rfl⟩;rw [five w g];decide
    · intro h;omega
  exact rule_eq (law k _) f

theorem unrestricted {k : Nat} (hk : 2≤k) (x : Board) (n : Nat)
    (u : 3≤n) (h : x.sum+1≤3*k) : L k ((n+2)::x)=L k (n::x)+2 := by
  have z (i : Nat) : Zone k (i::x) := by
    have v := clipped i x
    have a := fourth x
    unfold Zone
    rw [G];omega
  exact local_period hk _ (by omega) (z _) (z _) (by omega)

/-- From the amended puzzle, b is the number taken from the large pile
and j is the number of singletons removed. -/
theorem openings {k : Nat} (hk : 2≤k) (t j b : Nat)
    (l : 1≤b+j) (u : b+j≤k) (v : b≤1) :
    L k ((3+2*t-b)::List.replicate (2*k+1-j) 1)%2=0 ↔ b=1 ∧ j=1 := by
  let w := List.replicate (2*k+1-j) 1
  have a : high w≤1 ∧ w.sum=2*k+1-j := unit_row _
  change L k ((3+2*t-b)::w)%2=0 ↔ _
  rw [show 3+2*t-b=3-b+2*t by omega,repeat_period hk w (3-b) t (by omega) (by omega)]
  have c := low_ones a.1
  have d := cons (3-b) w
  have p := (by_total hk ((3-b)::w) (by rw [List.sum_cons];omega)).1
  simp only [Cold,B,C,F] at p
  omega

theorem poster :
    L 1000 (1::List.replicate 2001 1)=4 ∧
    L 1000 (3::List.replicate 2001 1)=5 ∧
    L 1000 (2000001::List.replicate 2001 1)=2000003 := by
  exact ⟨(puzzle (k:=1000) (by decide) 0).1,
    (puzzle (k:=1000) (by decide) 0).2,
    (puzzle (k:=1000) (by decide) 999999).2⟩

end Caps
