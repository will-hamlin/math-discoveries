import Play

/-! A local game inside a larger one. Only marks outside the pattern
may connect its hidden cells to another part. Deleting the local game
also deletes those shared marks. -/
namespace Strip
set_option linter.unusedSimpArgs false

structure Inside (x s : Pos) : Prop where
  w : sub x.w s.w
  b : sub x.b s.b
  boundary : apart (near x.size) (s.w ∖ₘ x.w)

def outside (x s : Pos) : Pos :=
  ⟨s.w ∖ₘ x.w, s.b ∖ₘ (x.b ||| near x.w)⟩

def Ports (x : Pos) (e : Nat) (s : Pos) : Prop :=
  sub (x.w &&& near (s.b ∖ₘ x.b)) e

/-- The part of the full turn that is visible inside x. -/
def project (x : Pos) (m : Nat) := advance x (m &&& x.b) (expose x m)

variable {x y s : Pos} {e m : Nat}

theorem Inside.size (h : Inside x s) : sub x.size s.size := size_sub h.w h.b

theorem Inside.valid (h : Inside x s) (hs : s.Valid) : x.Valid :=
  (separate (separate hs h.b).symm h.w).symm

theorem outside_valid (hs : s.Valid) (x : Pos) : (outside x s).Valid :=
  (separate (separate hs (diff_sub _ _)).symm (diff_sub _ _)).symm

theorem outside_le (x s : Pos) : (outside x s).size ≤ s.size :=
  (size_sub (s := outside x s) (t := s) (diff_sub _ _) (diff_sub _ _)).le

theorem project_size (x : Pos) (m : Nat) : sub (project x m).size x.size := by
  apply subset.mpr
  intro i
  simp only [project,advance,Pos.size,expose,hor,hdiff,hand]
  grind

theorem project_eq (h : sub m x.b) : project x m = play x m := by
  unfold project play
  rw [show m &&& x.b = m from h]

theorem project_empty (a : apart m x.b) (b : apart x.w (near m)) :
    project x m = x := by
  apply Pos.ext <;> apply ext <;> intro i <;>
    have ha := disjoint.mp a i <;> have hb := disjoint.mp b i <;>
    simp only [project,advance,expose,hdiff,hor,hand] at * <;> grind

theorem Inside.next (h : Inside x s) (m : Nat) : Inside (project x m) (play s m) := by
  have wx := subset.mp h.w
  have bx := subset.mp h.b
  constructor
  · apply subset.mpr
    intro i
    specialize wx i
    simp only [project,play,advance,expose,hdiff,hand]
    grind
  · apply subset.mpr
    intro i
    specialize wx i
    specialize bx i
    simp only [project,play,advance,expose,hor,hdiff,hand]
    grind
  apply separate (near_out h.boundary (project_size x m))
  apply subset.mpr
  intro i
  simp only [project,play,advance,expose,hdiff,hand]
  grind

theorem Inside.local_step (h : Inside x s) (hm : sub m x.b) : Inside (play x m) (play s m) :=
  project_eq hm ▸ h.next m

theorem Inside.no_external (h : Inside x s) :
    apart (near (s.w ∖ₘ x.w)) x.w := separate (noEdge h.boundary) (incl_left _ _)

theorem Inside.local_only (h : Inside x s) (hm : sub m x.b) :
    expose s m = expose x m := by
  have a := near_out h.boundary (hm.trans (incl_right x.w _))
  apply ext
  intro i
  have ha := disjoint.mp a i
  have hw := subset.mp h.w i
  simp only [expose,hdiff,hand] at *
  grind

theorem Inside.released (h : Inside x s) (hm : sub m x.b) :
    sub (outside (play x m) (play s m)).b s.b := by
  apply subset.mpr
  intro i
  simp only [outside,play,h.local_only hm,advance,hdiff,hor]
  grind

theorem Ports.next (p : Ports x e s) (h : Inside x s) (m : Nat) :
    Ports (project x m) (e &&& (project x m).w) (play s m) := by
  have fresh : sub ((play s m).b ∖ₘ (project x m).b) ((s.b ∖ₘ x.b) ||| (s.w ∖ₘ x.w)) := by
    apply subset.mpr
    intro i
    simp only [project,play,advance,expose,hand,hor,hdiff]
    grind
  have a := mono fresh
  rw [near_or] at a
  apply subset.mpr
  intro i
  have hp := subset.mp p i
  have ha := subset.mp a i
  have hb := disjoint.mp h.no_external i
  have hw := subset.mp (show sub (project x m).w x.w from diff_sub _ _) i
  simp only [hand,hor] at *
  grind

theorem external_step (hs : s.Valid) (h : Inside x s) (hm : sub m (outside x s).b) :
    project x m = x ∧ outside x (play s m) = play (outside x s) m := by
  have a : apart m x.b := by
    apply disjoint.mpr
    intro i
    have ha := subset.mp hm i
    simp only [outside,hdiff,hor] at *
    grind
  have b : apart x.w (near m) := by
    apply apart.symm
    apply noEdge
    apply disjoint.mpr
    intro i
    have ha := subset.mp hm i
    simp only [outside,hdiff,hor] at *
    grind
  refine ⟨project_empty a b,?_⟩
  apply Pos.ext <;> apply ext <;> intro i <;>
    have ha := disjoint.mp h.boundary i <;> have hb := disjoint.mp b i <;>
    have hc := subset.mp h.w i <;> have hd := subset.mp h.b i <;>
    have he := disjoint.mp hs i <;>
    simp only [outside,Pos.size,play,advance,expose,near_or,hdiff,hand,hor] at * <;> grind

theorem outside_move (hm : sub m s.b) (a : apart m x.b) (b : apart x.w (near m)) :
    sub m (outside x s).b := by
  apply subset.mpr
  intro i
  have hx := disjoint.mp (noEdge b.symm) i
  have ha := disjoint.mp a i
  have hs := subset.mp hm i
  simp only [outside,hdiff,hor] at *
  grind

theorem clean_inside (h : Inside x s) (hs : clean s) : clean x := by
  have e : sub s.w (x.w ||| (s.w ∖ₘ x.w)) := by
    apply subset.mpr
    intro i
    simp only [hor,hdiff]
    grind
  have a := mono e
  rw [near_or] at a
  apply subset.mpr
  intro i hi
  have ha := subset.mp a i (subset.mp hs i (subset.mp h.b i hi))
  have hb := disjoint.mp (noEdge h.boundary) i
  simp only [hor,Pos.size] at *
  grind

end Strip
