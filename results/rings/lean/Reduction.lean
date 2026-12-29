import Extend

/-!
A gap extension can be tested before considering moves that merely
fill seats in already visited rooms. The special case d=1 needs the
union of the endpoint sets, rather than either endpoint by itself.
-/
namespace Rings
open Rooms Classical
noncomputable section

variable {n m d : Nat} {E : Graph n} {z : Route n} {s t : State n m}

def finalBoard (n m : Nat) : State n m := fun _ => allSeats

theorem final_loses (E : Graph n) (m : Nat) : Losing E (finalBoard n m) := by
  rw [Losing]
  intro t g _
  exact g.1 (funext fun v => under_eq (g.2 v).1 (below_all _))

theorem filled_only (E : Graph n) (hold : ∀ v, s v ≠ empty) :
    Losing E s ↔ s = finalBoard n m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    rw [Losing] at h
    refine h _ ⟨hn,?_⟩ (final_loses E m)
    intro v
    refine ⟨below_all _,?_⟩
    intro i _ hi
    obtain ⟨j,hj⟩ := present.mp (hold v)
    exact ⟨v,j,hj,Or.inl ⟨rfl,fun e => hi (e.symm ▸ hj)⟩⟩
  · rintro rfl
    exact final_loses _ _

def ShortWin (E : Graph n) (z : Route n) (d : Nat) (s : State n m) : Prop :=
  ∃ t, Move E s t ∧ ¬Fits z d t ∧ Losing E t

theorem no_zero (h : Fits z 0 s) : ¬ShortWin E z 0 s := by
  rintro ⟨t,g,ne,_⟩
  apply ne
  intro v
  have none : ¬Hole z 0 v := by rintro ⟨i,hi,hd,_⟩; omega
  exact iff_of_false ((grows g.2).active (fun e => none ((h v).mp e))) none

theorem one_entered (h : Fits z 1 s) (g : Grow E s t) (k : ¬Fits z 1 t) :
    ∀ v, t v ≠ empty := by
  intro v hv
  have hv' := (h v).mp (below_empty (hv ▸ grows g v))
  obtain ⟨i,hi,hd,rfl⟩ := hv'
  apply k
  intro w
  constructor
  · intro e
    exact (h _).mp (below_empty (e ▸ grows g w))
  · rintro ⟨j,hj,hj',rfl⟩
    rwa [show j=i by omega]

theorem one_win (hm : 0 < m) (a : Arc E z 1) (h : Fits z 1 s) :
    ShortWin E z 1 s ↔ Covers (tips z 1 s) := by
  constructor
  · rintro ⟨t,g,k,l⟩
    have e := (filled_only E (one_entered h g.2 k)).mp l
    subst t
    intro i
    have := ((grow_gap a h).mp g.2).2 1 (by decide) (by decide) i trivial
    exact Or.imp And.right And.right this
  · intro u
    have none : ¬Fits z 1 (finalBoard n m) :=
      fun k => (full_valid hm).1 (k.inside 1 (by decide) (by decide))
    refine ⟨finalBoard n m,⟨fun e => none (e ▸ h),?_⟩,none,final_loses _ _⟩
    apply (grow_gap a h).mpr
    refine ⟨fun _ => below_all _,?_⟩
    intro i hi hd j _
    have e : i=1 := by omega
    exact (u j).imp (fun a => ⟨e,a⟩) (fun a => ⟨e,a⟩)

/-- The induction hypothesis for every smaller gap in the same graph. -/
def SolvedBelow (E : Graph n) (m d : Nat) :=
  ∀ {e : Nat} {y : Route n} {u : State n m}, e < d → Arc E y e → Fits y e u →
    (Losing E u ↔ Label y e u)

theorem many_win (hm : 0 < m) (a : Arc E z d) (h : Fits z d s)
    (hd : 2 ≤ d) (ih : SolvedBelow E m d) :
    ShortWin E z d s ↔ Enters d (tips z d s) := by
  constructor
  · rintro ⟨t,g,k,l⟩
    obtain ⟨i,j,c,f⟩ := has_cut a h g.2 hd k
    have ht := ((ih c.small (c.arc a) f).mp l).2
    exact ⟨i,j,c,_,(separate (c.distinct a) hm _ _).mp ht,c.forced a h g.2⟩
  · rintro ⟨i,j,c,q,hq,bound⟩
    have e := (separate (c.distinct a) hm _ _).mpr hq
    have f := pack_fits hm (eligible_valid e.1.1) (skip z i) (rest d i j)
    have t := pack_tips (c.arc a) e.1.2
    have new := c.new_room a h f
    refine ⟨_,⟨new.1,c.legal a h f (pack_solid _ _ _) ?_⟩,new.2,
      (ih c.small (c.arc a) f).mpr ⟨pack_solid _ _ _,?_⟩⟩
    · rwa [t]
    · rwa [t]

theorem reduction (hm : 0 < m) (a : Arc E z d) (h : Fits z d s)
    (ih : SolvedBelow E m d) :
    eligible d (tips z d s) ↔ ¬ShortWin E z d s := by
  cases d with
  | zero => exact iff_of_true (h.valid a) (no_zero h)
  | succ d =>
    cases d with
    | zero => rw [one (h.valid a),one_win hm a h]
    | succ d => rw [avoid (h.valid a) (by omega),many_win hm a h (by omega) ih]

end
end Rings
