import TreeSolution

/-! Closed form for every starting seat on a straight corridor. -/
namespace Rooms
noncomputable section

variable {n m : Nat} {r v w : Fin n}

/-- The ordinary path on n vertices. -/
def path (n : Nat) : Graph n := fun v w => v.val + 1 = w.val ∨ w.val + 1 = v.val

namespace Path

def parent (r v : Fin n) : Fin n :=
  if h : v.val < r.val then ⟨v.val + 1,by omega⟩
  else if r.val < v.val then ⟨v.val - 1,by omega⟩ else r

def height (r v : Fin n) : Nat :=
  if v.val < r.val then v.val else if r.val < v.val then n - 1 - v.val else n

theorem relation (v w r : Fin n) : (w ≠ r ∧ parent r w = v) ↔
    (w.val + 1 = v.val ∧ v.val ≤ r.val) ∨ (v.val + 1 = w.val ∧ r.val ≤ v.val) := by
  unfold parent
  split
  · simp only [Ne,Fin.ext_iff]
    omega
  · split <;> simp only [Ne,Fin.ext_iff] <;> omega

def rooted (r : Fin n) : Rooting (path n) r where
  parent := parent r
  height := height r
  fixed := by simp [parent]
  rises := by
    intro v h
    simp only [height,parent,Ne,Fin.ext_iff] at *
    repeat' split
    all_goals (try simp only at *)
    all_goals omega
  links := by
    intro v w
    rw [relation,relation]
    unfold path
    omega

theorem child : (rooted r).Child v w ↔
    (w.val + 1 = v.val ∧ v.val ≤ r.val) ∨ (v.val + 1 = w.val ∧ r.val ≤ v.val) :=
  relation v w r

/-- The restriction from an arm of d empty rooms, including d = 0. -/
def arm (m d : Nat) := m - d % (m + 1)

@[simp] theorem arm_zero (m : Nat) : arm m 0 = m := by simp [arm]
theorem arm_le (m d : Nat) : arm m d ≤ m := Nat.sub_le ..

theorem arm_succ (m d : Nat) : arm m (d+1) = charge m (arm m d) := by
  have aux : (d+1) % (m+1) = (d % (m+1) + 1) % (m+1) := by
    rw [Nat.add_mod d 1 (m+1),Nat.add_mod (d % (m+1)) 1 (m+1),Nat.mod_mod]
  have h := Nat.mod_lt d (show 0 < m+1 by omega)
  unfold arm charge
  rw [aux]
  by_cases he : d % (m+1) = m
  · rw [he,Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (show d % (m+1) + 1 < m+1 by omega)]
    split <;> omega

def formula (m : Nat) (r v : Fin n) :=
  min (if v.val ≤ r.val then arm m v.val else m)
    (if r.val ≤ v.val then arm m (n - 1 - v.val) else m)

theorem le_formula {k : Nat} : k ≤ formula m r v ↔
    k ≤ m ∧ (v.val ≤ r.val → k ≤ arm m v.val) ∧
      (r.val ≤ v.val → k ≤ arm m (n - 1 - v.val)) := by
  have := arm_le m v.val
  have := arm_le m (n - 1 - v.val)
  unfold formula
  split <;> split <;> omega

theorem left_arm (hv : w.val < r.val) : formula m r w = arm m w.val := by
  unfold formula
  rw [if_pos (by omega : w.val ≤ r.val),if_neg (by omega : ¬r.val ≤ w.val)]
  exact Nat.min_eq_left (arm_le ..)

theorem right_arm (hv : r.val < w.val) : formula m r w = arm m (n - 1 - w.val) := by
  unfold formula
  rw [if_neg (by omega : ¬w.val ≤ r.val),if_pos (by omega : r.val ≤ w.val)]
  exact Nat.min_eq_right (arm_le ..)

theorem formula_rec {k : Nat} :
    k ≤ formula m r v ↔ k ≤ m ∧
      ∀ w, (rooted r).Child v w → 0 < formula m r w → k < formula m r w := by
  rw [le_formula]
  constructor
  · rintro ⟨hk,hl,hr⟩
    refine ⟨hk,?_⟩
    intro w hw
    rcases child.mp hw with ⟨he,hv⟩ | ⟨he,hv⟩
    · have h := hl hv
      rw [← he,arm_succ] at h
      rw [left_arm (by omega : w.val < r.val)]
      exact (le_charge hk).mp h
    · have h := hr hv
      rw [show n-1-v.val = n-1-w.val+1 by omega,arm_succ] at h
      rw [right_arm (by omega : r.val < w.val)]
      exact (le_charge hk).mp h
  · rintro ⟨hk,h⟩
    refine ⟨hk,?_,?_⟩
    · intro hv
      by_cases hz : v.val = 0
      · rw [hz,arm_zero]
        exact hk
      · let w : Fin n := ⟨v.val - 1, by omega⟩
        have he : w.val + 1 = v.val := by change v.val - 1 + 1 = v.val; omega
        have h' := h w (child.mpr (Or.inl ⟨he,hv⟩))
        rw [left_arm (by omega : w.val < r.val)] at h'
        rw [← he,arm_succ]
        exact (le_charge hk).mpr h'
    · intro hv
      by_cases hz : n - 1 - v.val = 0
      · rw [hz,arm_zero]
        exact hk
      · let w : Fin n := ⟨v.val + 1, by omega⟩
        have he : v.val + 1 = w.val := rfl
        have h' := h w (child.mpr (Or.inr ⟨he,hv⟩))
        rw [right_arm (by omega : r.val < w.val)] at h'
        rw [show n-1-v.val = n-1-w.val+1 by omega,arm_succ]
        exact (le_charge hk).mpr h'

theorem score_formula (m : Nat) (r v : Fin n) :
    (rooted r).score m v = formula m r v := by
  have eq (w) (_h : (rooted r).Child v w) :
      (rooted r).score m w = formula m r w := score_formula m r w
  have test (k : Nat) : k ≤ (rooted r).score m v ↔ k ≤ formula m r v := by
    rw [(rooted r).le_score,formula_rec]
    constructor
    · rintro ⟨hk,h⟩
      refine ⟨hk,?_⟩
      intro w hw
      rw [← eq w hw]
      exact h w hw
    · rintro ⟨hk,h⟩
      refine ⟨hk,?_⟩
      intro w hw
      rw [eq w hw]
      exact h w hw
  exact Nat.le_antisymm ((test _).mp (Nat.le_refl _)) ((test _).mpr (Nat.le_refl _))
termination_by (rooted r).height v
decreasing_by exact (rooted r).lower _h

theorem path_open (i : Fin m) (r : Fin n) : Losing (path n) (start r i) ↔
    min (arm m r.val) (arm m (n-1-r.val)) = 1 := by
  rw [(rooted r).opening,score_formula]
  simp [formula]

end Path
end
end Rooms
