import Trim

/-! A hidden leaf and its sole vacant neighbor can be deleted together.
Even after the neighbor becomes playable, taking it gives away a spare. -/
namespace Strip
set_option linter.unusedSimpArgs false

def erase (s : Pos) (a : Nat) : Pos := ⟨s.w ∖ₘ a,s.b ∖ₘ a⟩
def tip (u i : Nat) := u ||| 2^i
structure Leaf (s : Pos) (u i : Nat) : Prop where
  inside : sub u s.w
  distinct : apart u (2^i)
  only : near u &&& s.size = 2^i

variable {s x : Pos} {u i a m e n : Nat}

@[simp] theorem hpow (i j : Nat) : has (2^i) j ↔ i = j := by simp [has,Nat.testBit_two_pow]
theorem erase_valid (h : s.Valid) (a : Nat) : (erase s a).Valid :=
  (separate (separate h (diff_sub _ _)).symm (diff_sub _ _)).symm

theorem erase_play (s : Pos) (a m : Nat) :
    play (erase s a) m = erase (play s m) a := by
  apply Pos.ext <;> apply ext <;> intro j <;>
    simp only [erase,play,advance,expose,hdiff,hand,hor] <;> grind

theorem Leaf.bad (l : Leaf s u i) (hs : s.Valid) (hm : legal s m)
    (hi : has m i) : Wins (play s m) := by
  apply win_spare (play_valid hs _)
  intro cl
  have none : apart (near u) (play s m).w := by
    apply disjoint.mpr
    intro j hj hw
    have hj' := iseq.mp l.only j
    have h1 := disjoint.mp hs j
    have h2 := subset.mp hm.2 i hi
    simp only [play,advance,Pos.size,hand,hor,hdiff,hpow] at hw hj'
    grind
  have edge : has (near u) i := by
    have a := iseq.mp l.only i
    simp only [hand,hpow] at a
    exact (a.mpr trivial).1
  obtain ⟨j,hj,dist⟩ := (near_iff _ _).mp edge
  have touch : has (near m) j := (near_iff _ _).mpr ⟨i,hi,by omega⟩
  have marked : has (play s m).b j := (hor _ _ _).mpr
    (.inr ((hand _ _ _).mpr ⟨subset.mp l.inside j hj,touch⟩))
  exact disjoint.mp (noEdge none) j (subset.mp cl j marked) hj

theorem Leaf.stays (l : Leaf s u i) (hs : s.Valid) (hm : legal s m)
    (hi : ¬has m i) : Leaf (play s m) u i := by
  have safe : apart (near u) m := by
    apply disjoint.mpr
    intro j hj hg
    have hem := iseq.mp l.only j
    have hb := subset.mp hm.2 j hg
    simp only [Pos.size,hand,hor,hpow] at hem
    grind
  refine ⟨?_,l.distinct,?_⟩
  · apply subset.mpr
    intro j hj
    have a := subset.mp l.inside j hj
    have b := disjoint.mp (noEdge safe) j
    simp only [play,advance,expose,hand,hdiff]
    grind
  · rw [play_size hs hm.2]
    apply ext
    intro j
    have e := iseq.mp l.only j
    simp only [hand,hdiff,hpow] at *
    grind

theorem Leaf.skip (l : Leaf s u i) (hs : s.Valid) (hm : legal s m)
    (hi : ¬has m i) : legal (erase s (tip u i)) m := by
  refine ⟨hm.1,subset.mpr ?_⟩
  intro j hj
  have a := subset.mp hm.2 j hj
  have b := disjoint.mp hs j
  have c := subset.mp l.inside j
  simp only [erase,tip,hdiff,hor,hpow]
  grind

theorem leaf_outcome (s : Pos) (hs : s.Valid) (l : Leaf s u i) :
    Wins s ↔ Wins (erase s (tip u i)) := by
  induction s using Wins.induct with
  | case1 s ih =>
    constructor
    · intro w
      obtain ⟨m,hm,loss⟩ := (wins hs).mp w
      have hi : ¬has m i := fun h => loss (l.bad hs hm h)
      apply wins_reply (erase_valid hs _) (l.skip hs hm hi)
      rw [erase_play]
      exact fun h => loss ((ih hs m hm (play_valid hs m) (l.stays hs hm hi)).mpr h)
    · intro w
      obtain ⟨m,hm,loss⟩ := (wins (erase_valid hs _)).mp w
      have h : legal s m := ⟨hm.1,hm.2.trans (diff_sub _ _)⟩
      have hi : ¬has m i := by
        have a := subset.mp hm.2 i
        simp only [erase,tip,hdiff,hor,hpow] at a
        grind
      apply wins_reply hs h
      rw [erase_play] at loss
      exact fun hw => loss ((ih hs m h (play_valid hs m) (l.stays hs h hi)).mp hw)

theorem private_cells (h : Inside x s) (p : Ports x e s)
    (ha : sub a x.w) (hp : apart a e) : apart (near a) (s.size ∖ₘ x.size) := by
  have a1 := near_out h.boundary (ha.trans (incl_left _ _))
  have a2 : apart (near (s.b ∖ₘ x.b)) a := by
    apply disjoint.mpr
    intro j hj hu
    exact disjoint.mp hp j hu (subset.mp p j
      ((hand _ _ _).mpr ⟨subset.mp ha j hu,hj⟩))
  apply disjoint.mpr
  intro j
  have m := disjoint.mp a1 j
  have b := disjoint.mp (noEdge a2) j
  simp only [Pos.size,hdiff,hor] at *
  grind

theorem remove_leaf (l : Leaf x u i) (ha : sub (tip u i) x.w)
    (hp : apart (tip u i) e) (next : Robust n (erase x (tip u i)) e) :
    Robust n x e := by
  intro s hs h p limit loss
  let z := tip u i
  have hidden : sub z s.w := ha.trans h.w
  have independent := private_cells h p ha hp
  have full : Leaf s u i := by
    refine ⟨l.inside.trans h.w,l.distinct,?_⟩
    rw [← l.only]
    have a : apart (near u) (s.size ∖ₘ x.size) := near_out independent (incl_left _ _)
    apply ext
    intro j
    have aj := disjoint.mp a j
    have sj := subset.mp h.size j
    simp only [hand,hdiff] at *
    grind
  rw [leaf_outcome s hs full]
  have local' : Inside (erase x z) (erase s z) := by
    have m : sub (erase x z).size x.size := size_sub (diff_sub _ _) (diff_sub _ _)
    constructor
    · apply subset.mpr
      intro j
      have := subset.mp h.w j
      simp only [erase,hdiff]
      grind
    · apply subset.mpr
      intro j
      have := subset.mp h.b j
      simp only [erase,hdiff]
      grind
    · apply separate (near_out h.boundary m)
      apply subset.mpr
      intro j
      simp only [erase,hdiff]
      grind
  have small : sub ((erase s z).b ∖ₘ (erase x z).b) (s.b ∖ₘ x.b) := by
    apply subset.mpr
    intro j
    simp only [erase,hdiff]
    grind
  have ports : Ports (erase x z) e (erase s z) := by
    apply sub.trans _ p
    apply subset.mpr
    intro j
    have := subset.mp (mono small) j
    simp only [erase,hand,hdiff] at *
    grind
  have le : sub (erase s z).size s.size := size_sub (diff_sub _ _) (diff_sub _ _)
  apply next _ (erase_valid hs z) local' ports (Nat.le_trans le.le limit)
  have keep : outside (erase x z) (erase s z) = outside x s := by
    apply Pos.ext
    · apply ext
      intro j
      have := subset.mp ha j
      simp only [erase,outside,hdiff,z]
      grind
    · apply ext
      intro j
      have hj := disjoint.mp independent j
      have hv := disjoint.mp hs j
      have hi := disjoint.mp (h.valid hs) j
      have hz := subset.mp hidden j
      have h1 := subset.mp h.w j
      have hl := iseq.mp (part_near ha) j
      simp only [erase,outside,Pos.size,hdiff,hor,z] at *
      grind
  rwa [keep]

end Strip
