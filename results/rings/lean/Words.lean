import Closure

/-! Decode a 2m-bit word as an ordered pair of sets of m labels.
Closure in the two halves has either direction independently. -/
namespace Rings.Packed
open Rooms Classical
noncomputable section

variable {m x y : Nat}

def view (m i : Nat) : Tip m :=
  (fun j => bit i j.val,fun j => bit i (m+j.val))

def Size (m x : Nat) := x < 2^(m+m)

private theorem chooseBits (w : Nat) (P : Nat → Prop) :
    ∃ x, x < 2^w ∧ ∀ i, i < w → (bit x i ↔ P i) := by
  induction w with
  | zero => exact ⟨0,by decide,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ w ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases a : P w
    · refine ⟨x ||| 2^w,Nat.or_lt_two_pow (Nat.lt_trans hx ?_) ?_,?_⟩
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      intro i hi
      rw [bor,bit_unit]
      by_cases he : w=i
      · subst i; simp [a]
      · rw [h i (by omega),or_iff_left he]
    · refine ⟨x,Nat.lt_trans hx (Nat.pow_lt_pow_right (by decide) (by omega)),?_⟩
      intro i hi
      by_cases he : w=i
      · subst i; simp [bit,Nat.testBit_lt_two_pow hx,a]
      exact h i (by omega)

theorem exists_view (p : Tip m) : ∃ x, Size m x ∧ view m x = p := by
  let P := fun i : Nat => if h : i<m then p.1 ⟨i,h⟩ else
    if g : i-m<m then p.2 ⟨i-m,g⟩ else False
  obtain ⟨x,hx,h⟩ := chooseBits (m+m) P
  refine ⟨x,hx,Prod.ext ?_ ?_⟩
  · funext j
    apply propext
    change bit x j.val ↔ _
    rw [h _ (by omega)]
    simp [P]
  · funext j
    apply propext
    change bit x (m+j.val) ↔ _
    rw [h _ (by omega)]
    simp [P,show ¬m+j.val<m by omega]

theorem view_eq (hx : Size m x) (hy : Size m y) :
    view m x = view m y ↔ x=y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h₁ : j<m
    · have e := congrFun (congrArg Prod.fst h) ⟨j,h₁⟩
      exact Bool.eq_iff_iff.mpr (Iff.of_eq e)
    by_cases h₂ : j<m+m
    · have e := congrFun (congrArg Prod.snd h) ⟨j-m,by omega⟩
      change bit x (m+(j-m)) = bit y (m+(j-m)) at e
      rw [show m+(j-m) = j by omega] at e
      exact Bool.eq_iff_iff.mpr (Iff.of_eq e)
    · exact (below hx (by omega : m+m ≤ j)).trans (below hy (by omega)).symm
  · rintro rfl; rfl

def orient (m : Nat) (a b : Bool) : Dir := fun j => if j<m then a else b

def goes (a : Bool) (X Y : Labels m) : Prop :=
  if a then Below X Y else Below Y X

theorem goes_iff (a : Bool) (X Y : Labels m) : goes a X Y ↔
    ∀ j, (X j ↔ Y j) ∨ (Y j ↔ a=true) := by
  cases a <;> simp only [goes,Below] <;> simp <;> grind

theorem reach_iff (hx : Size m x) (hy : Size m y) (a b : Bool) :
    Reach (orient m a b) (m+m) x y ↔
      goes a (view m x).1 (view m y).1 ∧ goes b (view m x).2 (view m y).2 := by
  rw [goes_iff,goes_iff]
  constructor
  · intro h
    constructor
    · intro i
      have g := h i.val
      simp [orient,show i.val < m+m by omega] at g
      exact g.imp Bool.eq_iff_iff.mp Bool.eq_iff_iff.mp
    · intro i
      have g := h (m+i.val)
      simp [orient,show ¬m+i.val<m by omega] at g
      exact g.imp Bool.eq_iff_iff.mp Bool.eq_iff_iff.mp
  · rintro ⟨l,r⟩ j
    by_cases h₁ : j<m
    · have g := (l ⟨j,h₁⟩).imp Bool.eq_iff_iff.mpr Bool.eq_iff_iff.mpr
      simpa [orient,h₁,show j<m+m by omega] using g
    by_cases h₂ : j<m+m
    · have g := (r ⟨j-m,by omega⟩).imp Bool.eq_iff_iff.mpr Bool.eq_iff_iff.mpr
      simp only [show m+(j-m) = j by omega] at g
      simpa [orient,h₁,h₂] using g
    · exact Or.inl ((below hx (by omega : m+m ≤ j)).trans (below hy (by omega)).symm)

def Shows (m : Nat) (f : Nat) (F : Layer m) :=
  ∀ i, Size m i → (bit f i ↔ F (view m i))

def closure (m : Nat) (a b : Bool) (f : Nat) :=
  (saturate (m+m) (orient m a b) f (m+m)).1

def maxes (m f : Nat) :=
  minus f (saturate (m+m) (orient m false false) f (m+m)).2

theorem closure_iff {f : Nat} {F : Layer m} (s : Shows m f F)
    (a b : Bool) (hy : Size m y) :
    bit (closure m a b f) y ↔ ∃ p, F p ∧
      goes a p.1 (view m y).1 ∧ goes b p.2 (view m y).2 := by
  rw [closure,all_iff hy]
  constructor
  · rintro ⟨x,hx,h,r⟩
    exact ⟨_,(s _ hx).mp h,(reach_iff hx hy a b).mp r⟩
  · rintro ⟨p,h,r⟩
    obtain ⟨x,hx,rfl⟩ := exists_view p
    exact ⟨_,hx,(s _ hx).mpr h,(reach_iff hx hy a b).mpr r⟩

theorem maxes_show {f : Nat} {F : Layer m} (s : Shows m f F) :
    Shows m (maxes m f) (Maximal F) := by
  intro y hy
  rw [maxes,rem,strict_iff hy,s y hy]
  constructor
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    intro p hp l
    obtain ⟨x,hx,rfl⟩ := exists_view p
    apply Classical.byContradiction
    intro ne
    exact n ⟨_,hx,(s _ hx).mpr hp,(reach_iff hx hy false false).mpr l,
      fun e => ne (congrArg _ e.symm)⟩
  · rintro ⟨h,t⟩
    refine ⟨h,?_⟩
    rintro ⟨x,hx,hb,hr,n⟩
    have e := t _ ((s _ hx).mp hb) ((reach_iff hx hy false false).mp hr)
    exact n ((view_eq hx hy).mp e.symm)

end
end Rings.Packed
