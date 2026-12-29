import Initial
import Triangular

/-! Only one two-layer tree with value k ≥ 4 can meet the bound.
It has 23 vertices and value seven. -/
namespace StoneValues.Trees
open Classical Graph Node Six
noncomputable section
variable {n l k d : Nat} {w : Fin n → Nat}

def predicted (d : Nat) := if d=5 then 7 else min (d+1) 6

theorem middle_value (h : Consecutive w d) (e : 2≤d) :
    (link 2 w).value=predicted d := by
  have t := observations ⟨min d 6,by omega⟩ (by simp [Nat.le_min,e])
  have u : ((link 2 w).score (single hub)=6 ↔ d=5) := by
    rw [hub_six h (by decide : 6≤6),cutoff d]
    have r : (atSix (shortList (min d 6)) 2=6 ↔ min d 6=5) := t.1
    rw [r]; omega
  have v : (link 2 w).score (single hub)≠predicted d := by
    unfold predicted
    split
    · next r => rw [u.mpr r]; omega
    · next r =>
      by_cases p : 5<d
      · rw [Nat.min_eq_right (by omega : 6≤d+1)]; exact fun q => r (u.mp q)
      · rw [Nat.min_eq_left (by omega : d+1≤6)]
        intro z
        have a := (hub_six h (by omega : d+1≤6)).mp z
        have b : min d 6+1<atSix (shortList (min d 6)) 2 := t.2.1 (by simp; omega)
        rw [Nat.min_eq_left (by omega : d≤6)] at b
        omega
  apply (opening _).unique
  constructor
  · intro s
    have y : 2≤predicted d := by unfold predicted; split <;> omega
    obtain ⟨i,_,f⟩ := big_opening y s v
    change headValue 2 w i=predicted d at f
    have a := heads 2 w i
    have b := (h.2 (w i)).mp ⟨i,rfl⟩
    by_cases g : w i≤5
    · rw [constant h e g] at f
      unfold predicted at f
      split at f <;> omega
    · have q := six_gone h (i:=i) (by omega) (by unfold predicted at f; split at f <;> omega)
      unfold predicted at f; split at f <;> omega
  · intro z hz
    by_cases a : z=0
    · subst z
      exact ⟨sun ⟨0,by decide⟩,opening_direct _ _ (by decide)⟩
    by_cases b : z=6
    · have g : d=5 := by unfold predicted at hz; split at hz <;> omega
      exact ⟨hub,(u.mpr g).trans b.symm⟩
    have y : z≤5 ∧ z≤d := by unfold predicted at hz; split at hz <;> omega
    obtain ⟨i,rfl⟩ := (h.2 z).mpr ⟨by omega,y.2⟩
    exact ⟨branch i,constant h e y.1⟩

theorem sharp (positive : ∀ i, 0<w i) (v : (link l w).value=k) (h : 4≤k) :
    k*(k-1)+4≤2*vertices l w ∧
      (2*vertices l w=k*(k-1)+4 →
        k=7 ∧ vertices l w=23 ∧ l=2 ∧ Consecutive w 5) := by
  refine ⟨(formula positive v h).1,?_⟩
  intro eq
  obtain ⟨a,b,r⟩ := exact_shape positive v h eq
  subst l
  have g : Consecutive w (k-2) := ⟨b,r⟩
  have u : k=predicted (k-2) := v.symm.trans (middle_value g (by omega))
  unfold predicted at u
  have y : k=7 := by split at u <;> omega
  rw [y] at eq g ⊢
  exact ⟨rfl,by omega,rfl,g⟩

theorem consecutive_stairs (k : Nat) (_h : 1≤k) : Consecutive (stairs k) (k-1) := by
  constructor
  · intro i j e; unfold stairs at e; omega
  · intro z
    constructor
    · rintro ⟨i,rfl⟩; unfold stairs; omega
    · rintro ⟨t,u⟩
      exact ⟨⟨z-1,by omega⟩,by simp only [stairs]; omega⟩

theorem attained :
    vertices 2 (stairs 6)=23 ∧ (tree 6 2).value=7 ∧
    2*vertices 2 (stairs 6)=(tree 6 2).value*((tree 6 2).value-1)+4 := by
  have s := order 2 6
  change 2*vertices 2 (stairs 6)=_ at s
  have v : (tree 6 2).value=7 :=
    middle_value (consecutive_stairs 6 (by decide)) (by decide)
  exact ⟨by omega,v,by rw [v]; omega⟩

theorem large_staircase (k : Nat) (h : 7≤k) : (tree k 2).value=6 := by
  have a := middle_value (consecutive_stairs k (by omega)) (by omega)
  unfold predicted at a
  unfold tree
  split at a <;> omega

end
end StoneValues.Trees
