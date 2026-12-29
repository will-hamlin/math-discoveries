import Gap

/-! For at least two empty rooms, either end can be entered separately,
and both can be entered at once. A shorter gap has distinct endpoints. -/
namespace Rings
open Rooms Classical
noncomputable section

variable {n m d l r : Nat} {E : Graph n} {z : Route n} {s t : State n m}

structure Cut (d l r : Nat) : Prop where
  many : 2 ≤ d
  left : l ≤ 1
  right : r ≤ 1
  advances : 0 < l+r

def skip (z : Route n) (l : Nat) : Route n := fun i => z (l+i)
def rest (d l r : Nat) := d-l-r

theorem Cut.small (c : Cut d l r) : rest d l r < d := by
  unfold rest
  have := c.many
  have := c.advances
  omega

theorem Cut.last (c : Cut d l r) : l + (rest d l r+1) = d+1-r := by
  unfold rest
  have := c.many
  have := c.left
  have := c.right
  omega

theorem Cut.arc (c : Cut d l r) (a : Arc E z d) : Arc E (skip z l) (rest d l r) := by
  have := c.last
  have := c.many
  have := c.left
  have := c.right
  constructor
  · intro i j hi hd hj e
    have := a.once (l+i) (l+j) (by omega) (by omega) (by omega) e
    omega
  · intro i hi hd w
    unfold skip
    rw [a.sides (l+i) (by omega) (by omega)]
    rw [show l+i-1 = l+(i-1) by omega, Nat.add_assoc]

theorem Cut.distinct (c : Cut d l r) (a : Arc E z d) :
    ¬ Same (skip z l) (rest d l r) := by
  intro he
  unfold Same skip at he
  rw [Nat.add_zero,c.last] at he
  have := c.many
  have := c.left
  have := c.right
  have := c.advances
  by_cases hl : l = 1
  · have := a.once l (d+1-r) (by omega) (by omega) (by omega) he
    omega
  · have := a.once (d+1-r) l (by omega) (by omega) (by omega) he.symm
    omega

theorem Cut.hole (c : Cut d l r) (v : Fin n) :
    Hole (skip z l) (rest d l r) v ↔ ∃ i, l < i ∧ i ≤ d-r ∧ z i = v := by
  have := c.many
  have := c.left
  have := c.right
  unfold Hole skip rest
  constructor
  · rintro ⟨i,hi,hd,e⟩
    exact ⟨l+i,by omega,by omega,e⟩
  · rintro ⟨i,hi,hd,e⟩
    exact ⟨i-l,by omega,by omega,by rw [show l+(i-l)=i by omega,e]⟩

theorem Cut.index (c : Cut d l r) (a : Arc E z d) {i : Nat} (hi : 0 < i) (hd : i ≤ d) :
    Hole (skip z l) (rest d l r) (z i) ↔ l < i ∧ i ≤ d-r := by
  rw [c.hole]
  constructor
  · rintro ⟨j,hj,hu,e⟩
    have := a.once i j hi hd (by omega) e.symm
    omega
  · rintro ⟨g,k⟩
    exact ⟨i,g,k,rfl⟩

theorem Cut.tips (c : Cut d l r) (z : Route n) (t : State n m) :
    Rings.tips (skip z l) (rest d l r) t = (t (z l), t (z (d+1-r))) := by
  simp only [Rings.tips,skip,Nat.add_zero,c.last]

theorem Cut.covered (c : Cut d l r) (a : Arc E z d)
    (h : Fits z d s) (g : Grow E s t)
    (hl : t (z 1) ≠ empty ↔ l=1) (hr : t (z d) ≠ empty ↔ r=1) :
    Fits (skip z l) (rest d l r) t := by
  have := c.many
  have := c.left
  have := c.right
  intro v
  by_cases hv : Hole z d v
  · obtain ⟨i,hi,hd,rfl⟩ := hv
    rw [c.index a hi hd]
    by_cases e : i=1
    · subst i
      have eq : t (z 1) = empty ↔ l ≠ 1 := by simp [←hl]
      rw [eq]
      omega
    by_cases f : i=d
    · subst i
      have eq : t (z d) = empty ↔ r ≠ 1 := by simp [←hr]
      rw [eq]
      omega
    refine iff_of_true (below_empty ?_) (by omega)
    intro j hj
    have := ((grow_gap a h).mp g).2 i hi hd j hj
    exact (this.elim (fun hh => e hh.1) (fun hh => f hh.1)).elim
  · have hold : s v ≠ empty := fun e => hv ((h v).mp e)
    refine iff_of_false ((grows g).active hold) ?_
    rw [c.hole]
    rintro ⟨i,hi,hd,e⟩
    exact hv ⟨i,by omega,by omega,e⟩

theorem has_cut (a : Arc E z d) (h : Fits z d s) (g : Grow E s t)
    (hd : 2 ≤ d) (diff : ¬Fits z d t) :
    ∃ l r, Cut d l r ∧ Fits (skip z l) (rest d l r) t := by
  by_cases hl : t (z 1) = empty
  · by_cases hr : t (z d) = empty
    · exfalso
      apply diff
      intro v
      constructor
      · intro e
        exact (h _).mp (below_empty (e ▸ grows g v))
      · rintro ⟨i,hi,hu,rfl⟩
        apply below_empty
        intro j hj
        rcases ((grow_gap a h).mp g).2 i hi hu j hj with ⟨e,_⟩|⟨e,_⟩
        · rw [e,hl] at hj; exact hj
        · rw [e,hr] at hj; exact hj
    · have c : Cut d 0 1 := ⟨hd,by decide,by decide,by decide⟩
      exact ⟨0,1,c,c.covered a h g (by simp [hl]) (by simp [hr])⟩
  · by_cases hr : t (z d) = empty
    · have c : Cut d 1 0 := ⟨hd,by decide,by decide,by decide⟩
      exact ⟨1,0,c,c.covered a h g (by simp [hl]) (by simp [hr])⟩
    · have c : Cut d 1 1 := ⟨hd,by decide,by decide,by decide⟩
      exact ⟨1,1,c,c.covered a h g (by simp [hl]) (by simp [hr])⟩

theorem Cut.new_room (c : Cut d l r) (a : Arc E z d) (h : Fits z d s)
    (k : Fits (skip z l) (rest d l r) t) : s ≠ t ∧ ¬Fits z d t := by
  have := c.many
  have := c.left
  have := c.right
  have := c.advances
  have ne : ¬Fits z d t := by
    intro y
    by_cases hl : l=1
    · have j := (c.index a (i := 1) (by omega) (by omega)).mp
        ((k _).mp (y.inside _ (by omega) (by omega)))
      omega
    · have j := (c.index a (i := d) (by omega) (by omega)).mp
        ((k _).mp (y.inside _ (by omega) (by omega)))
      omega
  exact ⟨fun e => ne (e ▸ h),ne⟩

end
end Rings
