import Lift

/-! A single verified reply table can support all extensions whose
additional cells are out of reach of the attack and reply. -/
namespace Strip
set_option linter.unusedSimpArgs false

def active (x : Pos) (e : Nat) := x.b ||| expose x x.b ||| e
def Safe (a : Nat) (x : Pos) (e : Nat) : Prop := Away a (active x e)

instance (a : Nat) (x : Pos) (e : Nat) : Decidable (Safe a x e) :=
  inferInstanceAs (Decidable (Away a (active x e)))

variable {a k n m p e r : Nat} {x : Pos}

theorem Safe.marks (g : Safe a x e) (k : Nat) : apart (near x.b) (cap a k) :=
  near_out (Away.boundary g k) ((incl_left _ _).trans (incl_left _ _))

theorem Safe.ports (g : Safe a x e) (k : Nat) : apart e (cap a k) := by
  have inc := incl_right (x.b ||| expose x x.b) e
  have f : Below a (active x e) := by
    rcases g with h|h
    · exact Or.inl h
    apply Or.inr
    apply ext
    intro i
    refine ⟨fun v => ?_,fun v => (hzero _ v).elim⟩
    have hit : has (active x e) (a+i) := by simpa only [has,Nat.testBit_shiftRight] using v
    have := bits_below h hit
    omega
  exact (separate (f.apart_cap k).symm inc).symm

theorem Safe.next (g : Safe a x e) (hm : sub m x.b) (hp : sub p e) (k : Nat) :
    apart (near (push x m p).b) (cap a k) := by
  apply near_out (Away.boundary g k)
  apply subset.mpr
  intro i
  have h := subset.mp (mono hm) i
  have z := subset.mp hp i
  simp only [active,push,advance,expose,hor,hdiff,hand]
  grind

theorem pad_expose {h : Nat} (g : apart (near m) h) (x : Pos) :
    expose (pad x h) m = expose x m := by
  apply ext
  intro i
  have := disjoint.mp g i
  simp only [expose,pad,hand,hor]
  grind

theorem pad_play {h : Nat} (g : apart (near m) h) (x : Pos) :
    play (pad x h) m = pad (play x m) h := by
  unfold play
  rw [pad_expose g]
  apply Pos.ext
  · apply ext
    intro i
    have := disjoint.mp g i
    simp only [advance,pad,expose,hor,hand,hdiff]
    grind
  · rfl

theorem pad_push (g : Safe a x e) (hm : sub m x.b) (hp : sub p e) (k : Nat) :
    push (pad x (cap a k)) m p = pad (push x m p) (cap a k) := by
  have f := near_out (g.marks k) hm
  unfold push
  rw [pad_expose f]
  apply Pos.ext
  · apply ext
    intro i
    have h1 := disjoint.mp f i
    have h2 := disjoint.mp (g.ports k) i
    have h3 := subset.mp hp i
    simp only [advance,pad,expose,hor,hand,hdiff]
    grind
  · rfl

theorem pad_clean {h : Nat} (g : apart (near x.b) h) (c : clean (pad x h)) : clean x := by
  apply subset.mpr
  intro i
  have h1 := disjoint.mp (noEdge g) i
  have h2 := subset.mp c i
  simp only [pad,near_or,hor] at *
  grind

theorem pad_replies (g : Safe a x e) (cert : Replies (Lift n a) x e) (k : Nat) :
    Replies (Uniform n) (pad x (cap a k)) e := by
  intro m p hm hp nz ca
  rw [pad_push g hm hp] at ca ⊢
  have h := g.next hm hp k
  obtain ⟨r,hr,q⟩ := cert _ _ hm hp nz (pad_clean h ca)
  refine ⟨r,hr,?_⟩
  rw [pad_play (near_out h hr.2)]
  have same (y : Pos) : e &&& (pad y (cap a k)).w = e &&& y.w := by
    apply ext
    intro i
    have := disjoint.mp (g.ports k) i
    simp only [pad,hand,hor]
    grind
  rw [same]
  exact q k

def Verified (n a : Nat) (x : Pos) (e : Nat) : Prop :=
  Safe a x e ∧ Replies (Lift n a) x e

theorem lift_step (known : Lift n a x e) (v : Verified n a x e) : Lift (n+1) a x e :=
  fun k => uniform_step (known k) (pad_replies v.1 v.2 k)

/-- When a position is short, use two tables. The second covers every
positive number of extra blocks. -/
theorem lift_split (h : a ≠ 0) (known : Lift n a x e) (v : Verified n 0 x e)
    (more : Verified n (a+25) (pad x (cap a 1)) e) : Lift (n+1) a x e := by
  intro k
  apply uniform_step (known k)
  cases k with
  | zero =>
    rw [cap_zero,pad_zero]
    simpa only [cap_fixed,pad_zero] using pad_replies v.1 v.2 0
  | succ k =>
    rw [Nat.add_comm k,cap_add h,← pad_twice,Nat.mul_one]
    exact pad_replies more.1 more.2 k

end Strip
