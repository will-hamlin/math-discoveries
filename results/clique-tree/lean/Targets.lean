import TreeGame

/-! A bottom-up target using only unvisited child branches. -/
namespace Rooms
open Classical
noncomputable section
variable {n m k : Nat} {E : Graph n} {r v w : Fin n}

def charge (m x : Nat) := if x = 0 then m else x - 1

theorem le_charge (hm : k ≤ m) {x : Nat} :
    k ≤ charge m x ↔ (0 < x → k < x) := by
  unfold charge
  split <;> omega

/-- Ignore all edges outside the selected branches. -/
def bound (m : Nat) (F : Fin n → Prop) (c : Fin n → Nat) :=
  (List.finRange n).foldr (fun w b => if F w then min (charge m (c w)) b else b) m

theorem le_bound {F : Fin n → Prop} {c : Fin n → Nat} :
    k ≤ bound m F c ↔ k ≤ m ∧ ∀ w, F w → 0 < c w → k < c w := by
  have aux (xs : List (Fin n)) :
      k ≤ xs.foldr (fun w b => if F w then min (charge m (c w)) b else b) m ↔
        k ≤ m ∧ ∀ w ∈ xs, F w → 0 < c w → k < c w := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      rw [List.foldr_cons]
      by_cases hw : F w
      · rw [if_pos hw, Nat.le_min, ih]
        constructor
        · rintro ⟨ha,hb,hc⟩
          refine ⟨hb,?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun _ => (le_charge hb).mp ha
          · exact hc y hy
        · rintro ⟨ha,hb⟩
          exact ⟨(le_charge ha).mpr (hb w (by simp) hw),ha,
            fun y hy => hb y (by simp [hy])⟩
      · rw [if_neg hw, ih]
        simp [hw]
  simpa only [bound,List.mem_finRange,forall_const] using aux (List.finRange n)

theorem bound_le (m : Nat) (F : Fin n → Prop) (c : Fin n → Nat) :
    bound m F c ≤ m := (le_bound.mp (Nat.le_refl _)).1

theorem bound_ext {F G : Fin n → Prop} {c d : Fin n → Nat}
    (h : ∀ w, F w ↔ G w) (he : ∀ w, F w → c w = d w) :
    bound m F c = bound m G d := by
  have aux (k : Nat) : k ≤ bound m F c ↔ k ≤ bound m G d := by
    rw [le_bound,le_bound]
    constructor
    · rintro ⟨hk,hk'⟩
      refine ⟨hk,?_⟩
      intro w hw
      have hf := (h w).mpr hw
      rw [← he w hf]
      exact hk' w hf
    · rintro ⟨hk,hk'⟩
      refine ⟨hk,?_⟩
      intro w hw
      rw [he w hw]
      exact hk' w ((h w).mp hw)
  exact Nat.le_antisymm ((aux _).mp (Nat.le_refl _)) ((aux _).mpr (Nat.le_refl _))

namespace Rooting
variable (T : Rooting E r)

/-- Target of an empty branch seen from the parent. -/
def score (m : Nat) (v : Fin n) : Nat :=
  bound m (T.Child v) (fun w => if _h : T.Child v w then score m w else 0)
termination_by T.height v
decreasing_by exact T.lower _h

theorem score_eq (m : Nat) (v : Fin n) :
    T.score m v = bound m (T.Child v) (T.score m) := by
  rw [score]
  exact bound_ext (fun _ => Iff.rfl) (fun w h => dif_pos h)

theorem le_score : k ≤ T.score m v ↔
    k ≤ m ∧ ∀ w, T.Child v w → 0 < T.score m w → k < T.score m w := by
  rw [T.score_eq]
  exact le_bound

theorem score_le (m : Nat) (v : Fin n) : T.score m v ≤ m :=
  (T.le_score.mp (Nat.le_refl _)).1

/-- Target for a room with some branches possibly already occupied. -/
def target (s : State n m) (v : Fin n) : Nat :=
  bound m (fun w => T.Child v w ∧ number (s w) = 0) (T.score m)

theorem le_target {s : State n m} :
    k ≤ T.target s v ↔ k ≤ m ∧
      ∀ w, T.Child v w → number (s w) = 0 → 0 < T.score m w → k < T.score m w := by
  simp only [target,le_bound,and_imp]

theorem target_le (s : State n m) (v : Fin n) :
    T.target s v ≤ m := bound_le ..

/-- Only occupied rooms are tested for equality. -/
def Balanced (s : State n m) : Prop :=
  ∀ v, 0 < number (s v) → number (s v) = T.target s v

theorem empty_below {s : State n m} (hs : T.Active s) (hv : number (s v) = 0)
    (hc : T.Child v w) : number (s w) = 0 := by
  by_cases h : 0 < number (s w)
  · have := hs.2 w h
    rw [hc.2,hv] at this
    contradiction
  · omega

theorem new_target {s t : State n m} (hs : T.Active s) (h : Grow E s t)
    (hv : number (s v) = 0) : T.target t v = T.score m v := by
  rw [T.score_eq m v]
  apply bound_ext
  · intro w
    refine ⟨And.left,fun hw => ⟨hw,?_⟩⟩
    have hz := T.empty_below hs hv hw
    have hu := number_mono (((T.grow_iff hs).mp h w).2)
    rw [allowed,if_neg (by omega : ¬0 < number (s w)),hw.2,hv] at hu
    omega
  · exact fun _ _ => rfl

theorem opening_target (i : Fin m) :
    T.target (start r i) r = T.score m r := by
  rw [T.score_eq m r]
  apply bound_ext
  · intro w
    refine ⟨And.left,fun hw => ⟨hw,?_⟩⟩
    have he : start r i w = fun _ => False := by
      funext j
      simp [start,hw.1]
    rw [he,none_count]
  · exact fun _ _ => rfl

end Rooting
end
end Rooms
