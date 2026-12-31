import Parity

namespace Seven
set_option maxHeartbeats 1700000

theorem period_two (x : Board) (ord : ordered x) (big : reach x) :
    loss x ↔ loss { x with f := x.f + 2 } := by
  rw [sharp ord big, sharp (by simp only [ordered] at ord ⊢; omega)
    (by simp only [reach] at big ⊢; omega)]
  simp [wants,gaps]

theorem tight :
    loss ⟨1,1,1,1,1,1⟩ ∧ ¬ loss ⟨1,1,1,1,1,3⟩ ∧ ¬ wants (gaps ⟨1,1,1,1,1,1⟩) 1 := by
  refine ⟨(binary _ (by unfold ordered; decide) (by decide)).mpr (by simp [tiny]),?_,?_⟩
  · rw [binary _ (by unfold ordered; decide) (by decide)]
    simp [tiny]
  exact none (by decide) _

/-- Three or four equal odd piles. The next pile e is even. -/
theorem tied (a d e f g : Nat) (oa : a%2=1) (od : d%2=1) (pe : e%2=0)
    (of' : f%2=1) (ad : a≤d) (de : d≤e) (ef : e≤f)
    (long : 3*a+d+e ≤ f+3) (top : 3*a+d+e+f ≤ g) :
    loss7 ⟨a,a,a,d,e,f⟩ g ↔ a=d := by
  have s : ordered ⟨a,a,a,d,e,f⟩ := by simp only [ordered]; omega
  rw [seven_even s (by simp only [reach]; omega) (by simp only [weight]; omega) (by simp only; omega)]
  simp [Fixed,oa,pe,of']

/-- If the fourth pile is larger, the only winning opening after sorting
takes from this pile and one of the first three. -/
theorem puzzle (a d e f g : Nat) (oa : a%2=1) (od : d%2=1) (pe : e%2=0)
    (of' : f%2=1) (ad : a<d) (de : d≤e) (ef : e≤f)
    (long : 3*a+d+e ≤ f+2) (top : 3*a+d+e+f ≤ g) (y : Board) (h : Nat) :
    exactTwo ⟨a,a,a,d,e,f⟩ g y h ∧ loss7 y h ↔
    y=⟨a-1,a,a,d-1,e,f⟩ ∧ h=g := by
  have test (z : Board) (k : Nat) (m : exactTwo ⟨a,a,a,d,e,f⟩ g z k) :
      loss7 z k ↔ Fixed z := by
    have ord := m.1.2.1
    simp only [exactTwo,drops,unit,weight,ordered] at m
    rw [projection z k (by unfold weight; omega)]
    apply determined z ord (by unfold reach; omega)
    simp only [gaps]; omega
  constructor
  · rintro ⟨m,p⟩
    have q := (test _ _ m).mp p
    cases y
    simp only [exactTwo,drops,unit,weight,ordered,Fixed,Board.mk.injEq] at m q ⊢
    rcases q with q|q
    · obtain ⟨l,u,v,w,z,r,t,b⟩ := m.1
      have ab : ∀ i k, i≤k → k≤i+1 → i=k ∨ i=k-1 := by omega
      rcases ab _ _ r.1 r.2 with j|j <;> rcases ab _ _ t.1 t.2 with k|k <;>
        rcases ab _ _ b.1 b.2 with n|n <;> omega
    · omega
  · rintro ⟨e1,e2⟩
    subst y h
    have m : exactTwo ⟨a,a,a,d,e,f⟩ g ⟨a-1,a,a,d-1,e,f⟩ g := by
      simp only [exactTwo,drops,unit,weight,ordered]
      omega
    exact ⟨m,(test _ _ m).mpr (by left; simp only; repeat' first | apply And.intro | trivial | rfl | omega)⟩

theorem transfer (f g : Nat) (odd : f%2=1) (long : 21 ≤ f) (top : 22+f ≤ g) :
    loss7 ⟨3,3,3,3,10,f⟩ g ∧ ¬ loss7 ⟨1,1,1,9,10,f⟩ g ∧
      ∀ y h, (exactTwo ⟨1,1,1,9,10,f⟩ g y h ∧ loss7 y h ↔ y=⟨0,1,1,8,10,f⟩ ∧ h=g) := by
  refine ⟨?_,?_,?_⟩
  · exact (tied 3 3 10 f g (by decide) (by decide) (by decide) odd (by decide)
      (by decide) (by omega) (by omega) (by omega)).mpr rfl
  · exact fun p => absurd ((tied 1 9 10 f g (by decide) (by decide) (by decide) odd
      (by decide) (by decide) (by omega) (by omega) (by omega)).mp p) (by decide)
  · exact puzzle 1 9 10 f g (by decide) (by decide) (by decide) odd (by decide)
      (by decide) (by omega) (by omega) (by omega)

end Seven
