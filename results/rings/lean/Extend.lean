import Cut

/-!
Exactly which endpoint pairs can be left on a shorter gap?
Coordinate j grows on the old endpoint or shrinks when entering
one new room. Every solid target satisfying the constraints is legal.
-/
namespace Rings
open Rooms Classical
noncomputable section

variable {n m d l r : Nat} {E : Graph n} {z : Route n} {s t : State n m}

def Limit (l r : Nat) (p q : Tip m) :=
  (l=0 → Below p.1 q.1) ∧ (l=1 → Below q.1 p.1) ∧
  (r=0 → Below p.2 q.2) ∧ (r=1 → Below q.2 p.2)

theorem Cut.forced (c : Cut d l r) (a : Arc E z d) (h : Fits z d s)
    (g : Grow E s t) :
    Limit l r (Rings.tips z d s) (Rings.tips (skip z l) (rest d l r) t) := by
  have := c.many
  rw [c.tips]
  have u := (grow_gap a h).mp g
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    subst l
    exact u.1 _
  · intro e
    subst l
    intro i hi
    have := u.2 1 (by omega) (by omega) i hi
    exact (this.resolve_right fun h => by omega).2
  · intro e
    subst r
    exact u.1 _
  · intro e
    subst r
    intro i hi
    have := u.2 d (by omega) (by omega) i hi
    exact (this.resolve_left fun h => by omega).2

theorem Cut.legal (c : Cut d l r) (a : Arc E z d) (h : Fits z d s)
    (k : Fits (skip z l) (rest d l r) t) (full : Solid (skip z l) (rest d l r) t)
    (bound : Limit l r (Rings.tips z d s) (Rings.tips (skip z l) (rest d l r) t)) :
    Grow E s t := by
  rw [c.tips] at bound
  have := c.many
  have := c.left
  have := c.right
  apply (grow_gap a h).mpr
  constructor
  · intro v
    by_cases hv : Hole z d v
    · rw [(h v).mpr hv]
      exact empty_below _
    have nh : ¬Hole (skip z l) (rest d l r) v := by
      rw [c.hole]
      rintro ⟨i,hi,hu,e⟩
      exact hv ⟨i,by omega,by omega,e⟩
    by_cases hl : v = skip z l 0
    · change v = z l at hl
      have he : l = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hv ⟨l,by omega,by omega,hl.symm⟩
      subst v
      subst l
      exact bound.1 rfl
    by_cases hr : v = skip z l (rest d l r+1)
    · unfold skip at hr
      rw [c.last] at hr
      have he : r = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hv ⟨d+1-r,by omega,by omega,hr.symm⟩
      subst v
      subst r
      exact bound.2.2.1 rfl
    rw [full v nh hl hr]
    exact below_all _
  · intro i hi hd j hj
    have ne : ¬Hole (skip z l) (rest d l r) (z i) := by
      intro hz
      rw [(k _).mpr hz] at hj
      exact hj
    rw [c.index a hi hd] at ne
    by_cases he : i=1
    · have el : l=1 := by omega
      subst i
      subst l
      exact Or.inl ⟨rfl,bound.2.1 rfl j hj⟩
    · have er : r=1 := by omega
      have ei : i=d := by omega
      subst i
      subst r
      exact Or.inr ⟨rfl,bound.2.2.2 rfl j hj⟩

def Enters (d : Nat) (p : Tip m) : Prop :=
  ∃ l r, Cut d l r ∧ ∃ q, layer (rest d l r) q ∧ Limit l r p q

theorem enters_iff {p : Tip m} :
    Enters (d+2) p ↔ (∃ q, layer (d+1) q ∧ Cross p q) ∨ (∃ q, layer d q ∧ Le q p) := by
  constructor
  · rintro ⟨l,r,c,q,h,b⟩
    have := c.left
    have := c.right
    have := c.advances
    by_cases hl : l=0
    · have hr : r=1 := by omega
      subst l
      subst r
      exact Or.inl ⟨q,h,Or.inr ⟨b.1 rfl,b.2.2.2 rfl⟩⟩
    · have hl : l=1 := by omega
      subst l
      by_cases hr : r=0
      · subst r
        exact Or.inl ⟨q,h,Or.inl ⟨b.2.1 rfl,b.2.2.1 rfl⟩⟩
      · have hr : r=1 := by omega
        subst r
        exact Or.inr ⟨q,h,b.2.1 rfl,b.2.2.2 rfl⟩
  · rintro (⟨q,h,(⟨u,v⟩|⟨u,v⟩)⟩ | ⟨q,h,u,v⟩)
    · exact ⟨1,0,⟨by omega,by decide,by decide,by decide⟩,q,h,
        by simp [Limit,u,v]⟩
    · exact ⟨0,1,⟨by omega,by decide,by decide,by decide⟩,q,h,
        by simp [Limit,u,v]⟩
    · exact ⟨1,1,⟨by omega,by decide,by decide,by decide⟩,q,h,
        by simp [Limit,u,v]⟩

theorem avoid {p : Tip m} (v : Valid p) (hd : 2 ≤ d) :
    eligible d p ↔ ¬Enters d p := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm,enters_iff,two_or_more v,not_or]

end
end Rings
