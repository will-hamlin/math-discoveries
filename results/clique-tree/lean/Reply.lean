import Targets

/-! The forced vector of counts in a move to a balanced state. -/
namespace Rooms.Rooting
open Classical
noncomputable section
variable {n m : Nat} {E : Graph n} {r v : Fin n} {s t : State n m}
variable (T : Rooting E r)

/-- Keep all visited rooms and enter precisely the branches whose
positive score fits the old supply at the parent. -/
def takeRoom (s : State n m) (v : Fin n) : Prop :=
  0 < number (s v) ∨
    (0 < T.score m v ∧ T.score m v ≤ number (s (T.parent v)))

def fill (s : State n m) (v : Fin n) : Nat :=
  bound m (fun w => T.Child v w ∧ ¬T.takeRoom s w) (T.score m)

def plan (s : State n m) (v : Fin n) : Nat :=
  if T.takeRoom s v then T.fill s v else 0

theorem fill_ge (s : State n m) (v : Fin n) : number (s v) ≤ T.fill s v := by
  refine le_bound.mpr ⟨number_le _,?_⟩
  rintro w ⟨hc,hn⟩ hp
  have h : ¬ T.score m w ≤ number (s v) := by
    intro he
    exact hn (Or.inr ⟨hp,by rw [hc.2]; exact he⟩)
  omega

theorem fill_empty (hs : T.Active s) (hv : number (s v) = 0) :
    T.fill s v = T.score m v := by
  rw [T.score_eq m v]
  apply bound_ext
  · intro w
    refine ⟨And.left, fun hc => ⟨hc,?_⟩⟩
    have hz := T.empty_below hs hv hc
    unfold takeRoom
    rw [hz,hc.2,hv]
    omega
  · exact fun _ _ => rfl

theorem plan_ok (hs : T.Active s) (v : Fin n) :
    number (s v) ≤ T.plan s v ∧ T.plan s v ≤ number (T.allowed s v) := by
  unfold plan allowed
  by_cases h : 0 < number (s v)
  · rw [if_pos (show T.takeRoom s v from Or.inl h),if_pos h,all_count]
    exact ⟨T.fill_ge s v, bound_le ..⟩
  · have hz : number (s v) = 0 := by omega
    rw [if_neg h,T.fill_empty hs hz,hz]
    split
    next ht => exact ⟨Nat.zero_le _,(Or.resolve_left ht h).2⟩
    · omega

theorem plan_pos (hs : T.Active s) (v : Fin n) :
    0 < T.plan s v ↔ T.takeRoom s v := by
  unfold plan
  split
  next ht =>
    refine ⟨fun _ => ht,?_⟩
    intro _
    by_cases hv : 0 < number (s v)
    · exact Nat.lt_of_lt_of_le hv (T.fill_ge _ _)
    · rw [T.fill_empty hs (by omega : number (s v) = 0)]
      exact (Or.resolve_left ht hv).1
  next hn => simp [hn]

/-- If the destination is balanced, its visited rooms are forced. -/
theorem forced_rooms (hs : T.Active s) (h : Grow E s t) (hb : T.Balanced t)
    (v : Fin n) : 0 < number (t v) ↔ T.takeRoom s v := by
  have mono (w) := number_mono (h w).1
  constructor
  · intro ht
    by_cases hv : 0 < number (s v)
    · exact Or.inl hv
    · have hu := number_mono (((T.grow_iff hs).mp h v).2)
      rw [allowed,if_neg hv] at hu
      have eq := hb v ht
      rw [T.new_target hs h (by omega : number (s v) = 0)] at eq
      exact Or.inr ⟨by omega,by omega⟩
  · rintro (hv | ⟨hp,hu⟩)
    · exact Nat.lt_of_lt_of_le hv (mono v)
    · by_cases he : v = r
      · subst v
        exact Nat.lt_of_lt_of_le hs.1 (mono r)
      · have hpar := mono (T.parent v)
        have hpos : 0 < number (t (T.parent v)) := by omega
        have hem : number (t v) = 0 → False := by
          intro hz
          have hle := Nat.le_of_eq (hb _ hpos)
          have hlt := (T.le_target.mp hle).2 v ⟨he,rfl⟩ hz hp
          omega
        exact Nat.pos_of_ne_zero hem

theorem target_fill (h : ∀ w, 0 < number (t w) ↔ T.takeRoom s w) (v : Fin n) :
    T.target t v = T.fill s v := by
  apply bound_ext
  · intro w
    rw [← h w]
    simp
  · exact fun _ _ => rfl

/-- All and only balanced destinations have the prescribed counts. -/
theorem plan_iff (hs : T.Active s) (h : Grow E s t) :
    T.Balanced t ↔ ∀ v, number (t v) = T.plan s v := by
  constructor
  · intro hb v
    have forced := T.forced_rooms hs h hb
    unfold plan
    split
    next hv => exact (hb _ ((forced v).mpr hv)).trans (T.target_fill forced v)
    next hv =>
      have he : ¬0 < number (t v) := fun hp => hv ((forced v).mp hp)
      omega
  · intro he v hv
    have forced (w) : 0 < number (t w) ↔ T.takeRoom s w := by
      rw [he w,T.plan_pos hs]
    rw [T.target_fill forced v,he v,plan,if_pos ((forced v).mp hv)]

theorem exists_balanced (hs : T.Active s) : ∃ t, Grow E s t ∧ T.Balanced t := by
  have ex (v : Fin n) := sandwich (T.old_allowed s v) (T.plan_ok hs v).1 (T.plan_ok hs v).2
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice ex
  have hg : Grow E s t := (T.grow_iff hs).mpr (fun v => ⟨(ht v).1,(ht v).2.1⟩)
  exact ⟨t,hg,(T.plan_iff hs hg).mpr fun v => (ht v).2.2⟩

theorem no_move (hs : T.Active s) (hb : T.Balanced s) (h : Move E s t) :
    ¬ T.Balanced t := by
  intro ht
  have refl : Grow E s s := fun v =>
    ⟨below_refl _,fun _ hi hn => False.elim (hn hi)⟩
  apply h.1
  funext v
  apply Classical.byContradiction
  intro hn
  have hlt := number_strict (h.2 v).1 hn
  rw [(T.plan_iff hs refl).mp hb v,(T.plan_iff hs h.2).mp ht v] at hlt
  omega

theorem reply (hs : T.Active s) (hb : ¬ T.Balanced s) :
    ∃ t, Move E s t ∧ T.Balanced t := by
  obtain ⟨t,hg,ht⟩ := T.exists_balanced hs
  exact ⟨t,⟨fun h => hb (h.symm ▸ ht),hg⟩,ht⟩

end
end Rooms.Rooting
