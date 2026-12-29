import Shift

/-! Adding k blocks of five full hidden columns to a right end.
The parameter a gives the bit index of the start of the new columns.
The special value a = 0 means that this position has fixed length. -/
namespace Strip
set_option linter.unusedSimpArgs false

def cap (a k : Nat) := if a = 0 then 0 else strip (5*k) <<< a
def pad (x : Pos) (h : Nat) : Pos := ⟨x.w ||| h,x.b⟩

def Below (a y : Nat) : Prop := a = 0 ∨ y >>> a = 0
def Away (a y : Nat) : Prop := a = 0 ∨ y >>> (a-5) = 0

instance (a y : Nat) : Decidable (Below a y) :=
  inferInstanceAs (Decidable (a = 0 ∨ y >>> a = 0))
instance (a y : Nat) : Decidable (Away a y) :=
  inferInstanceAs (Decidable (a = 0 ∨ y >>> (a-5) = 0))

theorem strip_add (m n : Nat) : strip (m+n) = strip m ||| (strip n <<< (5*m)) := by
  induction m with
  | zero => simp [strip]
  | succ m ih =>
    rw [Nat.succ_add,strip,ih,← sh_or,sh_twice,strip,Nat.or_assoc,
      Nat.mul_succ]

theorem cap_zero (a : Nat) : cap a 0 = 0 := by simp [cap,strip]
theorem cap_fixed (k : Nat) : cap 0 k = 0 := by simp [cap]
theorem pad_zero (x : Pos) : pad x 0 = x := by simp [pad]
theorem pad_twice (x : Pos) (h g : Nat) : pad (pad x h) g = pad x (h ||| g) := by
  simp only [pad,Nat.or_assoc]

theorem cap_add {a : Nat} (h : a ≠ 0) (m k : Nat) :
    cap a (m+k) = cap a m ||| cap (a+25*m) k := by
  have h' : a+25*m ≠ 0 := by omega
  simp only [cap,if_neg h,if_neg h',Nat.mul_add,strip_add,← sh_or,sh_twice]
  rw [show 5*(5*m)+a=a+25*m by omega]

theorem cap_shift {a : Nat} (h : a ≠ 0) (k d : Nat) :
    cap a k <<< d = cap (a+d) k := by
  have h' : a+d ≠ 0 := by omega
  simp only [cap,if_neg h,if_neg h',sh_twice]

theorem pad_shift (x : Pos) (h d : Nat) :
    shift (pad x h) d = pad (shift x d) (h <<< d) := by
  simp only [shift,pad,sh_or]

theorem pad_size (x : Pos) (h : Nat) : (pad x h).size = x.size ||| h := by
  simp only [pad,Pos.size,Nat.or_assoc,Nat.or_comm h]

theorem bits_below {y a i : Nat} (h : y >>> a = 0) (hy : has y i) : i < a := by
  apply Classical.byContradiction
  intro g
  have q : has (y >>> a) (i-a) := by
    simpa only [has,Nat.testBit_shiftRight,show a+(i-a)=i by omega] using hy
  rw [h] at q
  exact hzero _ q

theorem Below.apart_cap {a y : Nat} (h : Below a y) (k : Nat) : apart y (cap a k) := by
  apply disjoint.mpr
  intro i hi hk
  unfold cap at hk
  split at hk
  · exact hzero _ hk
  · have hu := (hsh _ _ _).mp hk
    have := bits_below (h.resolve_left (by assumption)) hi
    omega

theorem Away.boundary {a y : Nat} (h : Away a y) (k : Nat) :
    apart (near y) (cap a k) := by
  apply disjoint.mpr
  intro i hi hk
  unfold cap at hk
  split at hk
  · exact hzero _ hk
  · have hu := (hsh _ _ _).mp hk
    obtain ⟨j,hj,d⟩ := (near_iff _ _).mp hi
    have := bits_below (h.resolve_left (by assumption)) hj
    omega

theorem strip_full (n : Nat) : sub (strip n) (near (strip n)) := by
  induction n with
  | zero => simp [strip,sub]
  | succ n ih =>
    have first : sub 15 (near 15) := by decide
    have second : sub (strip n <<< 5) (near (strip n <<< 5)) := by
      rw [sub,sh_near,show strip n &&& near (strip n) = strip n from ih]
    rw [strip,near_or]
    exact union_sub (first.trans (incl_left _ _)) (second.trans (incl_right _ _))

theorem cap_full (a k : Nat) : sub (cap a k) (near (cap a k)) := by
  by_cases h : a = 0
  · simp [cap,h,sub]
  · simp only [cap,if_neg h,sub,sh_near,
      show strip (5*k) &&& near (strip (5*k)) = strip (5*k) from strip_full _]

theorem padded_trim {x : Pos} {a : Nat} (h : Away a (isolates x)) (k : Nat) :
    isolates (pad x (cap a k)) = isolates x ∧
    trimmed (pad x (cap a k)) = pad (trimmed x) (cap a k) := by
  have fixed : isolates (pad x (cap a k)) = isolates x := by
    apply ext
    intro i
    have hit := subset.mp (cap_full a k) i
    have clear := disjoint.mp (noEdge (h.boundary k)) i
    simp only [pad,isolates,near_or,hor,hdiff] at *
    grind
  refine ⟨fixed,?_⟩
  unfold trimmed
  rw [fixed]
  apply Pos.ext
  · apply ext
    intro i
    have hit := subset.mp (cap_full a k) i
    have clear := disjoint.mp (noEdge (h.boundary k)) i
    have h' : ¬(has (cap a k) i ∧ has (isolates x) i) := by
      rintro ⟨as,bs⟩
      exact clear (hit as) bs
    simp only [pad,hor,hdiff]
    grind
  · rfl

end Strip
