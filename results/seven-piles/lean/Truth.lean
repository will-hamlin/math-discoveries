import Phases
import Moves
import Project
import Five

namespace Seven
set_option maxHeartbeats 1600000

def TrueRow (r : Row) :=
  ∀ f, mass r ≤ f+3 → edge r ≤ f → (loss (board r f) ↔ wants r f)

def Below (r : Row) :=
  ∀ m, (m ∈ single ∨ m ∈ double) → ok r m → TrueRow (sub r m)

theorem face_zero {r : Row} (z : r.a = 0) : TrueRow r := by
  intro f _ ord
  let u : Row := ⟨r.b,r.c,r.d,r.e,f-edge r⟩
  have e : board r f = Five.face u := by
    simp only [board,Five.face,u,edge,Board.mk.injEq,z,Nat.zero_add] at *
    repeat' first | apply And.intro | trivial | rfl | omega
  rw [e,Five.correct]
  simp only [Five.label,u,edge,beq_iff_eq,Bool.and_eq_true,wants,tag,z]
  unfold edge at ord
  by_cases q : r.c%2=0 ∧ r.e%2=0
  · simp [q.1,q.2]
    omega
  · simp [q] <;> omega

theorem barred {r : Row} (positive : 0 < r.a) (lt : Below r) (t : tag r = 0) : TrueRow r := by
  intro f big ord
  have hi := room positive big
  refine iff_of_false ?_ (none t f)
  intro p
  rw [loss] at p
  rcases absent t with ⟨m,hm,live⟩|⟨⟨u,hu,first⟩,⟨v,hv,second⟩⟩
  · obtain ⟨okm,nz⟩ := active live
    have e := decrease (masks.1.mp hm) okm
    have weak := smaller okm
    have row := lt m (.inl hm) okm
    have denied : ¬ wants (sub r m) f := fun h =>
      p _ (lower_row (by omega) okm (.inl hm)) ((row f (by omega) (by omega)).mpr h)
    exact p _ (lower_both (by omega) okm hm)
      ((row _ (by omega) (by omega)).mpr ((flip nz (by omega)).mpr denied))
  · have take {m : Row} (hm : m ∈ double) (val : ends r m = f%2+1) : False := by
      have legal := (active (show ends r m ≠ 0 by omega)).1
      rw [ends,if_pos legal] at val
      have e := decrease (masks.2.mp hm) legal
      apply p _ (lower_row (by omega) legal (.inr hm))
      apply (lt m (.inr hm) legal f (by omega) (Nat.le_trans (smaller legal) ord)).mpr
      unfold wants
      omega
    rcases (show f%2=0 ∨ f%2=1 by omega) with s|s
    · exact take hu (by omega)
    · exact take hv (by omega)

theorem regular {r : Row} (positive : 0 < r.a) (lt : Below r) (t : tag r ≠ 0) {f : Nat} (big : mass r≤f+3)
    (h : wants r f) (last : ¬ loss (board r (f-1))) : loss (board r f) := by
  have hi := room positive big
  rw [loss]
  intro y m
  rcases options m with rfl|⟨p,hp,v,rfl|rfl⟩|⟨p,hp,v,rfl⟩
  · exact last
  · have e := decrease (masks.1.mp hp) v
    have hh := smaller v
    have dead := (present t).1 p hp
    rw [ends,if_pos v] at dead
    exact fun hy => none dead _ ((lt p (.inl hp) v _ (by omega) (by omega)).mp hy)
  · have e := decrease (masks.1.mp hp) v
    have hh := smaller v
    have dead := (present t).1 p hp
    rw [ends,if_pos v] at dead
    exact fun hy => none dead _ ((lt p (.inl hp) v _ (by omega) (by omega)).mp hy)
  · have e := decrease (masks.2.mp hp) v
    have hh := smaller v
    intro hy
    have w := (lt p (.inr hp) v _ (by omega) (by omega)).mp hy
    by_cases d : ends r p = 0
    · rw [ends,if_pos v] at d
      exact none d _ w
    exact (against t v hp d f).mp w h

theorem paired {r m : Row} (positive : 0 < r.a) (lt : Below r) (t : tag r ≠ 0)
    (p : m ∈ double) (w : ends r m ≠ 0) : TrueRow r := by
  have v := (active w).1
  have e := decrease (masks.2.mp p) v
  have strike (n : Nat) (k : mass r≤n+4) (ord : edge r ≤ n) (d : ¬ wants r n) : ¬ loss (board r n) := by
    intro q
    rw [loss] at q
    exact q _ (lower_row ord v (.inr p))
      ((lt m (.inr p) v n (by omega) (Nat.le_trans (smaller v) ord)).mpr ((against t v p w n).mpr d))
  intro f big ord
  have hi := room positive big
  constructor
  · exact fun q => Classical.byContradiction fun d => strike f (by omega) ord d q
  · intro h
    exact regular positive lt t big h (strike _ (by omega) (by omega) fun u => (flip t (by omega)).mp u h)

theorem plain {r : Row} (positive : 0 < r.a) (a : tag r = 1) (b : r.b%2=0) (d : r.d%2=0) :
    TrueRow r := by
  intro f big ord
  have hi := room positive big
  have q : r.a%2=0 ∧ r.c%2=0 ∧ r.e%2=0 := by
    unfold tag at a
    split at a
    · assumption
    split at a <;> (try split at a) <;> omega
  have good (u : Nat) (hu : u%2=0) : loss (board r u) := by
    apply even <;> simp only [board] <;> omega
  by_cases v : f%2=0
  · exact iff_of_true (good _ v) (.inl ⟨a,v⟩)
  refine iff_of_false ?_ (by simp [wants,a,v])
  intro s
  rw [loss] at s
  exact s _ (lower_last (by omega)) (good _ (by omega))

theorem free {r : Row} (positive : 0 < r.a) (lt : Below r) (t : 3 ≤ tag r) (b : r.b=0) (d : r.d=0) :
    TrueRow r := by
  have q : r.a%2=1 ∧ r.c%2=1 ∧ r.e%2=1 ∧ tag r=3 := by
    have flags : r.a%2=1 ∧ r.c%2=1 ∧ r.e%2=1 := by
      unfold tag at t
      split at t <;> (try split at t) <;> (try split at t) <;> omega
    exact ⟨flags.1,flags.2.1,flags.2.2,by simp [tag,flags.1,flags.2.1,flags.2.2,d] <;> omega⟩
  have base_eq : base r = r := by
    cases r
    simp only [base,Row.mk.injEq] at *
    simp [b,d]
  have start : loss (board r (mass r-3)) ↔ wants r (mass r-3) := by
    have residue : (mass r-3)%2=0 := by unfold mass; omega
    simp [wants,q.2.2.2,first,base_eq,residue]
  have nz : tag r ≠ 0 := by omega
  have M : 5 ≤ mass r := by unfold mass; omega
  intro f
  induction f with
  | zero => omega
  | succ f ih =>
    intro big ord
    have hi := room positive big
    rcases (show f+1=mass r-3 ∨ mass r≤f+3 by omega) with basecase|deeper
    · rw [basecase]; exact start
    have prev := ih deeper (by omega)
    have ph := flip nz (f:=f+1) (by omega)
    simp only [Nat.add_sub_cancel] at ph
    constructor
    · intro h
      rw [loss] at h
      have no : ¬ loss (board r f) := h _ (lower_last (by omega))
      exact Classical.byContradiction fun w => no (prev.mpr (ph.mpr w))
    · intro w
      exact regular positive lt nz big w fun z => ph.mp (prev.mp z) w

theorem formula (r : Row) : TrueRow r := by
  induction he : mass r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have lt : Below r := by
      intro m p v
      rcases p with h|h
      · have e := decrease (masks.1.mp h) v; exact ih _ (by omega) _ rfl
      · have e := decrease (masks.2.mp h) v; exact ih _ (by omega) _ rfl
    by_cases z : r.a=0
    · exact face_zero z
    have pos : 0 < r.a := by omega
    by_cases t : tag r=0
    · exact barred pos lt t
    rcases (present t).2.2 with ⟨m,p,w⟩|⟨a,b,d⟩|⟨a,b,d⟩
    · exact paired pos lt t p w
    · exact plain pos a b d
    · exact free pos lt a b d

end Seven
