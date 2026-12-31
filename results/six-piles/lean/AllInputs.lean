import Trial
import Extra

namespace Six

set_option maxHeartbeats 900000

theorem limits {j : Nat} {y : Board} (sj : j≤2) (sy : sorted y) (p : onInputs j y) :
    (y.a-y.w=0 ∧ (y.b-y.a)%2=0 ∧ (y.c-y.b)%2=0 ∧ y.b-y.a=y.d-y.c) ∧
      (y.e-y.d=0 ∨ j=1 ∧ y.e-y.d=2) := by
  have v := constraints (remote sj sy p)
  refine ⟨v,last_gap sj v.2.1 v.2.2.1 ?_⟩
  intro a b c r
  have tr := action sy p (a:=a) (b:=b) (c:=c) (d:=0) (h:=0) r
  simpa only [v.1,←v.2.2.2,Nat.add_zero,Nat.zero_add] using tr

theorem on_two {y : Board} (sy : sorted y) (p : onInputs 2 y) : uniform y := by
  obtain ⟨⟨u,_,_,vs⟩,r⟩ := limits (by decide) sy p
  have t : y.e-y.d=0 := by omega
  have tr := action sy p (a:=7) (b:=0) (c:=0) (d:=0) (h:=3) (by decide)
  simp only [u,t,←vs,Nat.add_zero,Nat.zero_add] at tr
  have no := (obstruction _ _).mp (tr.mp ((obstruction 0 0).mpr ⟨rfl,rfl⟩))
  unfold sorted at sy
  refine ⟨y.w,?_⟩
  cases y
  simp only [Board.mk.injEq] at *
  repeat' first | constructor | rfl | omega

theorem complete_classification : AllThree := by
  intro y sy
  refine ⟨⟨?_,fun h => ((slices 0 (by decide) y sy).mpr h).2⟩,⟨?_,?_⟩,
    ⟨on_two sy,fun h x hx _ => (all_positions y sy).mpr h x hx⟩⟩
  · intro p
    have info := limits (by decide) sy p
    refine ⟨y.w,(y.b-y.a)/2,(y.c-y.b)/2,?_⟩
    unfold sorted at sy
    cases y
    simp only [Board.mk.injEq] at *
    repeat' first | constructor | rfl | omega
  · intro p
    obtain ⟨v,d⟩ := limits (by decide) sy p
    unfold sorted at sy
    rcases d with d|d
    · left
      refine ⟨y.w,(y.b-y.a)/2,(y.c-y.b)/2,?_⟩
      cases y
      simp only [Board.mk.injEq] at *
      repeat' first | constructor | rfl | omega
    · right
      refine ⟨y.w,(y.b-y.a)/2,(y.c-y.b)/2,?_⟩
      cases y
      simp only [Board.mk.injEq] at *
      repeat' first | constructor | rfl | omega
  · rintro (h|h)
    · exact ((slices 1 (by decide) y sy).mpr h).2
    · exact extra_works h

end Six
