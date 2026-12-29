import Robust

/-! Cut a pattern into a first part and its remainder. A mark shared
between them is assigned to the first part as an extra attack. The
remainder can use its ordinary losing strategy. -/
namespace Strip
set_option linter.unusedSimpArgs false

variable {x y s : Pos} {e n : Nat}

theorem Inside.trans (a : Inside x y) (b : Inside y s) : Inside x s := by
  refine ⟨a.w.trans b.w,a.b.trans b.b,?_⟩
  have c := near_out b.boundary a.size
  apply disjoint.mpr
  intro i
  have h := disjoint.mp a.boundary i
  have g := disjoint.mp c i
  simp only [hdiff] at *
  grind

theorem Inside.rest (_a : Inside x y) (b : Inside y s) :
    Inside (outside x y) (outside x s) := by
  have size : sub (outside x y).size y.size := size_sub (diff_sub _ _) (diff_sub _ _)
  constructor
  · apply subset.mpr
    intro i
    have hw := subset.mp b.w i
    simp only [outside,hdiff]
    grind
  · apply subset.mpr
    intro i
    have hb := subset.mp b.b i
    simp only [outside,hdiff]
    grind
  · apply separate (near_out b.boundary size)
    apply subset.mpr
    intro i
    simp only [outside,hdiff]
    grind

theorem part_near {w v : Nat} (h : sub w v) :
    near v = near w ||| near (v ∖ₘ w) := by
  rw [← near_or]
  apply congrArg near
  apply ext
  intro i
  have := subset.mp h i
  simp only [hor,hdiff]
  grind

theorem outside_twice (a : Inside x y) (s : Pos) :
    outside (outside x y) (outside x s) = outside y s := by
  apply Pos.ext
  · apply ext
    intro i
    have hw := subset.mp a.w i
    simp only [outside,hdiff]
    grind
  · apply ext
    intro i
    have hb := subset.mp a.b i
    simp only [outside,hdiff,hor,part_near a.w]
    grind

def guards (x y : Pos) (e : Nat) := x.w &&& (e ||| near (y.b ∖ₘ x.b))

theorem Ports.part (p : Ports y e s) (a : Inside x y) :
    Ports x (guards x y e) s := by
  have h : sub (s.b ∖ₘ x.b) ((s.b ∖ₘ y.b) ||| (y.b ∖ₘ x.b)) := by
    apply subset.mpr
    intro i
    simp only [hdiff,hor]
    grind
  have m := Strip.mono h
  rw [near_or] at m
  apply subset.mpr
  intro i
  have h1 := subset.mp p i
  have h2 := subset.mp m i
  have h3 := subset.mp a.w i
  simp only [guards,hand,hor] at *
  grind

theorem Ports.rest (p : Ports y e s) (x : Pos) :
    Ports (outside x y) (e ∖ₘ x.w) (outside x s) := by
  have h : sub ((outside x s).b ∖ₘ (outside x y).b) (s.b ∖ₘ y.b) := by
    apply subset.mpr
    intro i
    simp only [outside,hdiff]
    grind
  apply subset.mpr
  intro i
  have h1 := subset.mp p i
  have h2 := subset.mp (Strip.mono h) i
  simp only [outside,hand,hdiff] at *
  grind

theorem glue (a : Inside x y) (first : Robust n x (guards x y e))
    (rest : Robust n (outside x y) (e ∖ₘ x.w)) : Robust n y e := by
  intro s hs b p lim h
  apply first _ hs (a.trans b) (p.part a) lim
  apply rest _ (outside_valid hs x) (a.rest b) (p.rest x)
    (Nat.le_trans (outside_le x s) lim)
  rwa [outside_twice a s]

end Strip
