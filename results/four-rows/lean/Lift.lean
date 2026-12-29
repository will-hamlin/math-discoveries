import Pad

/-! Transport reduction certificates through all finite extensions.
A pattern tagged a represents the positions pad x (cap a k), k ≥ 0,
translated to any horizontal location. -/
namespace Strip
set_option linter.unusedSimpArgs false

def Lift (n a : Nat) (x : Pos) (e : Nat) : Prop :=
  ∀ k, Uniform n (pad x (cap a k)) e

variable {n a z u i e : Nat} {x y : Pos}

theorem lift_fixed (h : Uniform n x e) : Lift n 0 x e := by
  intro k
  rwa [cap_fixed,pad_zero]

theorem lift_inert (n a w : Nat) : Lift n a ⟨w,0⟩ 0 := fun _ => uniform_inert _ _

theorem lift_match (h : Lift n z x e) (m d : Nat)
    (grow : a = 0 ∨ z ≠ 0 ∧ a = z + 25*m + d) :
    Lift n a (shift (pad x (cap z m)) d) (e <<< d) := by
  intro k j
  have join (p : Nat) : Uniform n (shift (pad x (cap z p)) d) (e <<< d) := by
    intro b
    rw [shift_twice,sh_twice]
    exact h p _
  rcases grow with rfl|⟨nz,rfl⟩
  · rw [cap_fixed,pad_zero]
    exact join m j
  · have more : z+25*m ≠ 0 := by omega
    have p := join (m+k) j
    rw [cap_add nz,← pad_twice,pad_shift,cap_shift more] at p
    exact p

theorem lift_trim (h : Away a (isolates x)) (q : Lift n a (trimmed x) (e ∖ₘ isolates x)) :
    Lift n a x e := by
  intro k
  apply uniform_trim
  rw [(padded_trim h k).1,(padded_trim h k).2]
  exact q k

theorem lift_leaf (l : Leaf x u i) (ha : sub (tip u i) x.w) (hp : apart (tip u i) e)
    (h : Away a u) (b : Below a (tip u i)) (q : Lift n a (erase x (tip u i)) e) :
    Lift n a x e := by
  intro k
  have g : Leaf (pad x (cap a k)) u i := by
    refine ⟨l.inside.trans (incl_left _ _),l.distinct,?_⟩
    rw [pad_size,Nat.and_or_distrib_left,l.only,
      show near u &&& cap a k = 0 from h.boundary k,Nat.or_zero]
  apply uniform_leaf g (ha.trans (incl_left _ _)) hp
  have eq : erase (pad x (cap a k)) (tip u i) = pad (erase x (tip u i)) (cap a k) := by
    apply Pos.ext
    · apply ext
      intro j
      have := disjoint.mp (b.apart_cap k) j
      simp only [erase,pad,hdiff,hor]
      grind
    · rfl
  rw [eq]
  exact q k

/-- The added columns lie in the second of the two pieces. -/
theorem lift_rest (h : Inside x y) (f : Away a x.size) (b : Below a x.w)
    (p : Lift n 0 x (guards x y e)) (q : Lift n a (outside x y) (e ∖ₘ x.w)) :
    Lift n a y e := by
  intro k
  have g : Inside x (pad y (cap a k)) := by
    refine ⟨h.w.trans (incl_left _ _),h.b,?_⟩
    apply disjoint.mpr
    intro j
    have h1 := disjoint.mp h.boundary j
    have h2 := disjoint.mp (f.boundary k) j
    simp only [pad,hdiff,hor] at *
    grind
  apply uniform_glue g
  · have v := p 0
    rw [cap_zero,pad_zero] at v
    exact v
  · have eq : outside x (pad y (cap a k)) = pad (outside x y) (cap a k) := by
      apply Pos.ext
      · apply ext
        intro j
        have := disjoint.mp (b.apart_cap k) j
        simp only [outside,pad,hdiff,hor]
        grind
      · rfl
    rw [eq]
    exact q k

/-- The added columns lie in the first of the two pieces. -/
theorem lift_first (h : Inside x y) (f : Away a (outside x y).w)
    (b : Away a y.b) (l : Below a e)
    (p : Lift n a x (guards x y e)) (q : Lift n 0 (outside x y) (e ∖ₘ x.w)) :
    Lift n a y e := by
  intro k
  have sep := noEdge (f.boundary k)
  have noMarks := noEdge (b.boundary k)
  have h1 : (pad y (cap a k)).w ∖ₘ (pad x (cap a k)).w = y.w ∖ₘ x.w := by
    apply ext
    intro j
    have a1 := disjoint.mp sep j
    have a2 := subset.mp (cap_full a k) j
    simp only [outside,pad,hor,hdiff] at *
    grind
  have g : Inside (pad x (cap a k)) (pad y (cap a k)) := by
    refine ⟨union_sub (h.w.trans (incl_left _ _)) (incl_right _ _),h.b,?_⟩
    rw [h1,pad_size,near_or]
    apply disjoint.mpr
    intro j
    have a1 := disjoint.mp sep j
    have a2 := disjoint.mp h.boundary j
    simp only [outside,hor] at *
    grind
  apply uniform_glue g
  · have same : guards (pad x (cap a k)) (pad y (cap a k)) e = guards x y e := by
      apply ext
      intro j
      have me := disjoint.mp (l.apart_cap k) j
      have mb := disjoint.mp (near_out (b.boundary k) (diff_sub y.b x.b)) j
      simp only [pad,guards,hand,hor]
      grind
    rw [same]
    exact p k
  · have rest : outside (pad x (cap a k)) (pad y (cap a k)) = outside x y := by
      apply Pos.ext h1
      apply ext
      intro j
      have hb := disjoint.mp noMarks j
      simp only [pad,outside,near_or,hor,hdiff]
      grind
    have same : e ∖ₘ (pad x (cap a k)).w = e ∖ₘ x.w := by
      apply ext
      intro j
      have he := disjoint.mp (l.apart_cap k) j
      simp only [pad,hor,hdiff]
      grind
    rw [rest,same]
    have v := q 0
    rwa [cap_zero,pad_zero] at v

end Strip
