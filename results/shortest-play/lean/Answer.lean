import NearNeed
import WideMoves
import Steps
import Question

namespace Seven.Clock
set_option maxHeartbeats 1400000

theorem near_sufficient (x : Board) (s : ordered x) (h : oddShape x) : almost x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have mod4 : (weight x+x.f+1)%4=0 := by
      rcases h with h|h|h
      · simp only [stagger,weight] at h ⊢; omega
      · simp only [triple,ordered,weight] at s h ⊢; omega
      · unfold nugget at h; rw [h]; decide
    have get (y : Board) (m : moore x y) : reply x y := by
      rcases h with h|h|h
      · exact stagger_reply h m
      · exact two_short h m
      · exact lone h m
    have hi := lower x s
    by_cases z : D x=0
    · omega
    obtain ⟨_,⟨y,m,rfl⟩,b⟩ := (dm x).next (by omega)
    obtain ⟨v,q,k⟩ := get y m
    have lo : D v%2=0 ∧ 2*D v+3≤weight x+x.f := by
      rcases k with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩
      · have := upper_wide v q.1.2.1 w; omega
      · have := sufficient v q.1.2.1 (.inr w); unfold minimal at this; omega
      · have a := lessMoore _ _ m
        have f := lessMoore _ _ q
        have := ih (weight v) (by omega) v q.1.2.1 w rfl
        unfold almost at this; omega
    by_cases evenY : D y%2=0
    · have := (dm y).delay evenY _ ⟨v,q,rfl⟩; omega
    have := (dm y).hurry (by omega) _ ⟨v,q,rfl⟩ lo.1
    unfold almost
    omega

theorem main_rows (x : Board) (s : ordered x) : (minimal x ↔ tightRow x) ∧
    (almost x ↔ nextRow x) := by
  have w : shape x ↔ tightRow x := by
    simp only [shape,paired,special,tightRow,ordered] at s ⊢
    constructor
    · rintro (a|b)
      · exact .inl a
      · right; omega
    · rintro (a|b)
      · exact .inl a
      · right; omega
  exact ⟨(Iff.intro (necessary_shape x s) (sufficient x s)).trans w,
    ⟨near_necessary x s,near_sufficient x s⟩⟩

def shortWin (x y : Board) : Prop :=
  (tightRow y ∧ T y+2=2*L x) ∨ (nextRow y ∧ T y+3=2*L x)

theorem all_moves {x y : Board} (m : moore x y) (e : L x%2=1) :
    shortWin x y ↔ D x=L x ∧ D y+1=D x := by
  have sx := m.1.1
  have sy := m.1.2.1
  obtain ⟨a,b⟩ := main_rows y sy
  have lx := lower x sx
  have ly := lower y sy
  have f := m.1.2.2.2.2.2.2.2
  have t := m.2
  unfold unit at f
  unfold shortWin
  rw [←a,←b]
  simp only [L,T,minimal,almost] at e ⊢
  constructor
  · intro v
    have p : D y%2=0 := by omega
    by_cases q : D x%2=0
    · have := (dm x).delay q _ ⟨y,m,rfl⟩; omega
    have := (dm x).hurry (by omega) _ ⟨y,m,rfl⟩ p
    omega
  · intro h
    omega

theorem at_floor (x : Board) (s : ordered x) : D x=L x ↔ fast x := by
  constructor
  · intro h
    by_cases e : D x%2=0
    · left
      apply (main_rows x s).1.mp
      have := lower x s
      unfold minimal; unfold L T at h; omega
    obtain ⟨_,⟨y,m,rfl⟩,v⟩ := (dm x).next (by omega)
    exact .inr ⟨by omega,y,m,(all_moves m (by omega)).mpr ⟨h,v.symm⟩⟩
  · rintro (h|⟨e,y,m,u⟩)
    · have := (main_rows x s).1.mpr h
      unfold minimal at this; unfold L T; omega
    exact ((all_moves m e).mp u).1

theorem classification : Classification := by
  intro x s
  obtain ⟨a,b⟩ := main_rows x s
  rw [d_loss]
  refine ⟨?_,?_,at_floor x s⟩
  · simp only [← a,minimal,T,eq_comm]
  · simp only [← b,almost,T,eq_comm]

theorem timing : Timing := by
  intro y t sy st p
  have q := divisible sy st p
  refine ⟨q,?_⟩
  intro x g s h
  have u : weight y+t=2*((weight y+t)/2) := by omega
  have a := error_exact sy st p u x g s h
  refine ⟨a,fun w => ?_⟩
  have n := mt (at_floor x s).mp w
  have b := lower x s
  have c := (shadow sy st p u x s).2.2 (by unfold L T at n; unfold floorD; omega)
  omega

end Seven.Clock
