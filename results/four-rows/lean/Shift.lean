import Leaf

/-! Translate a local proof by an arbitrary nonnegative number of bits.
The board has a left edge. Only neighbors intersected with a translated
mask commute with this operation. -/
namespace Strip
set_option linter.unusedSimpArgs false

theorem hsh (s d i : Nat) : has (s <<< d) i ↔ d ≤ i ∧ has s (i-d) := by
  simp [has,Nat.testBit_shiftLeft]

theorem sh_same {x y d : Nat} : x <<< d = y <<< d ↔ x = y := by
  refine ⟨fun h => ?_,congrArg (· <<< d)⟩
  simpa only [Nat.shiftLeft_shiftRight] using congrArg (· >>> d) h

theorem sh_nonzero {x d : Nat} : x <<< d ≠ 0 ↔ x ≠ 0 := by
  have h := @sh_same x 0 d
  rw [Nat.zero_shiftLeft] at h
  exact not_congr h

theorem sh_twice (x a b : Nat) : (x <<< a) <<< b = x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

theorem sh_or (x y d : Nat) : (x <<< d) ||| (y <<< d) = (x ||| y) <<< d := by
  apply ext
  intro i
  simp only [hor,hsh]
  grind

theorem sh_and (x y d : Nat) : (x <<< d) &&& (y <<< d) = (x &&& y) <<< d := by
  apply ext
  intro i
  simp only [hand,hsh]
  grind

theorem sh_diff (x y d : Nat) : (x <<< d) ∖ₘ (y <<< d) = (x ∖ₘ y) <<< d := by
  apply ext
  intro i
  simp only [hdiff,hsh]
  grind

theorem sh_sub {x y d : Nat} : sub (x <<< d) (y <<< d) ↔ sub x y := by
  rw [sub,sh_and,sh_same]
  rfl

theorem sh_apart {x y d : Nat} : apart (x <<< d) (y <<< d) ↔ apart x y := by
  unfold apart
  rw [sh_and]
  simpa only [Nat.zero_shiftLeft] using (@sh_same (x &&& y) 0 d)

theorem sh_preimage {m b d : Nat} (h : sub m (b <<< d)) :
    ∃ u, sub u b ∧ m = u <<< d := by
  have e : m = (m >>> d) <<< d := by
    apply ext
    intro i
    have h1 := subset.mp h i
    simp only [hsh] at *
    have h2 : d ≤ i → (has (m >>> d) (i-d) ↔ has m i) := by
      intro a
      simp only [has,Nat.testBit_shiftRight,show d+(i-d)=i by omega]
    grind
  refine ⟨m >>> d,(sh_sub (d := d)).mp ?_,e⟩
  rwa [← e]

theorem hsh_near (s d i : Nat) (hi : d ≤ i) :
    has (near (s <<< d)) i ↔ has (near s) (i-d) := by
  simp only [near_iff,hsh]
  constructor
  · rintro ⟨j,⟨a,h⟩,g⟩
    exact ⟨_,h,by omega⟩
  · rintro ⟨j,h,g⟩
    exact ⟨j+d,⟨by omega,by simpa only [Nat.add_sub_cancel]⟩,by omega⟩

theorem sh_near (x y d : Nat) :
    (x <<< d) &&& near (y <<< d) = (x &&& near y) <<< d := by
  apply ext
  intro i
  have a := hsh_near y d i
  simp only [hand,hsh]
  grind

theorem sh_near' (x y d : Nat) :
    near (x <<< d) &&& (y <<< d) = (near x &&& y) <<< d := by
  rw [Nat.and_comm,sh_near,Nat.and_comm y]

theorem sh_cut (x y d : Nat) :
    (x <<< d) ∖ₘ near (y <<< d) = (x ∖ₘ near y) <<< d := by
  apply ext
  intro i
  have a := hsh_near y d i
  simp only [hdiff,hsh]
  grind

def shift (x : Pos) (d : Nat) : Pos := ⟨x.w <<< d,x.b <<< d⟩

theorem shift_twice (x : Pos) (a b : Nat) :
    shift (shift x a) b = shift x (a+b) := by simp only [shift,sh_twice]

theorem sh_size (x : Pos) (d : Nat) : (shift x d).size = x.size <<< d := sh_or _ _ _

theorem sh_legal (x : Pos) (m d : Nat) :
    legal (shift x d) (m <<< d) ↔ legal x m := by
  simp only [legal,shift,sh_nonzero,sh_sub]

theorem sh_clean (x : Pos) (d : Nat) : clean (shift x d) ↔ clean x := by
  simp only [clean,shift,sub,sh_near,sh_same]

theorem sh_play (x : Pos) (m d : Nat) : play (shift x d) (m <<< d) = shift (play x m) d := by
  simp only [shift,play,advance,expose,sh_near,sh_diff,sh_or]

theorem sh_push (x : Pos) (m p d : Nat) :
    push (shift x d) (m <<< d) (p <<< d) = shift (push x m p) d := by
  simp only [shift,push,advance,expose,sh_near,sh_or,sh_diff]

theorem sh_inside {x y : Pos} (h : Inside x y) (d : Nat) :
    Inside (shift x d) (shift y d) := by
  refine ⟨sh_sub.mpr h.w,sh_sub.mpr h.b,?_⟩
  rw [sh_size]
  simp only [shift,apart,sh_diff,sh_near',show near x.size &&& (y.w ∖ₘ x.w) = 0 from h.boundary,
    Nat.zero_shiftLeft]

theorem sh_guards (x y : Pos) (e d : Nat) :
    guards (shift x d) (shift y d) (e <<< d) = guards x y e <<< d := by
  simp only [guards,shift,Nat.and_or_distrib_left,sh_diff,sh_near,sh_and,sh_or]

theorem sh_outside (x y : Pos) (d : Nat) :
    outside (shift x d) (shift y d) = shift (outside x y) d := by
  have f (a b c : Nat) : a ∖ₘ (b ||| c) = (a ∖ₘ b) ∖ₘ c := by
    apply ext
    intro i
    simp only [hdiff,hor]
    grind
  simp only [outside,shift,f,sh_diff,sh_cut]

theorem sh_trim (x : Pos) (d : Nat) :
    trimmed (shift x d) = shift (trimmed x) d := by
  simp only [trimmed,isolates,shift,sh_cut,sh_diff]

theorem sh_tip (u i d : Nat) : tip (u <<< d) (i+d) = tip u i <<< d := by
  have h : 2^(i+d) = (2^i) <<< d := by rw [Nat.shiftLeft_eq,Nat.pow_add]
  rw [tip,h,sh_or]
  rfl

theorem sh_leaf {x : Pos} {u i : Nat} (h : Leaf x u i) (d : Nat) :
    Leaf (shift x d) (u <<< d) (i+d) := by
  have a : 2^(i+d) = (2^i) <<< d := by rw [Nat.shiftLeft_eq,Nat.pow_add]
  refine ⟨sh_sub.mpr h.inside,by rw [a]; exact sh_apart.mpr h.distinct,?_⟩
  rw [a,sh_size,sh_near',h.only]

def Uniform (n : Nat) (x : Pos) (e : Nat) : Prop :=
  ∀ d, Robust n (shift x d) (e <<< d)

variable {n e u i : Nat} {x y : Pos}

theorem uniform_replies (cert : Replies (Uniform n) x e) (d : Nat) :
    Replies (Robust n) (shift x d) (e <<< d) := by
  intro m p hm hp nz ca
  obtain ⟨m',hm',rfl⟩ := sh_preimage (b := x.b) (d := d) hm
  obtain ⟨p',hp',rfl⟩ := sh_preimage hp
  rw [sh_or] at nz
  rw [sh_push,sh_clean] at ca
  obtain ⟨r,hr,k⟩ := cert _ _ hm' hp' (sh_nonzero.mp nz) ca
  refine ⟨r <<< d,?_,?_⟩
  · rwa [sh_push,sh_legal]
  · rw [sh_push,sh_play]
    change Robust n _ ((e <<< d) &&& ((play (push x m' p') r).w <<< d))
    rw [sh_and]
    exact k d

theorem uniform_step (known : Uniform n x e) (cert : Replies (Uniform n) x e) :
    Uniform (n+1) x e :=
  fun d => robust_step (known d) (uniform_replies cert d)

theorem uniform_inert (n w : Nat) : Uniform n ⟨w,0⟩ 0 := by
  intro d
  simp only [shift,Nat.zero_shiftLeft]
  exact robust_inert

theorem uniform_glue (h : Inside x y) (a : Uniform n x (guards x y e))
    (b : Uniform n (outside x y) (e ∖ₘ x.w)) : Uniform n y e := by
  intro d
  apply glue (sh_inside h d)
  · rw [sh_guards]
    exact a d
  · rw [sh_outside]
    change Robust n _ ((e <<< d) ∖ₘ (x.w <<< d))
    rw [sh_diff]
    exact b d

theorem uniform_trim (a : Uniform n (trimmed x) (e ∖ₘ isolates x)) : Uniform n x e := by
  intro d
  apply remove_traps
  rw [sh_trim]
  simpa only [isolates,shift,sh_cut,sh_diff] using a d

theorem uniform_leaf (l : Leaf x u i) (ha : sub (tip u i) x.w) (hp : apart (tip u i) e)
    (a : Uniform n (erase x (tip u i)) e) : Uniform n x e := by
  intro d
  apply remove_leaf (sh_leaf l d) <;> rw [sh_tip]
  · exact sh_sub.mpr ha
  · exact sh_apart.mpr hp
  · simpa only [erase,shift,sh_diff] using a d

end Strip
