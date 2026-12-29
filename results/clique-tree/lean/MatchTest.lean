import FreePaths

/-! Sufficiency, necessity and uniqueness of the static matching test. -/
namespace Rooms
noncomputable section
variable {n m : Nat} {E : Graph n} {v p w r : Fin n}

namespace Roots
variable (A : Roots E) {M : Matching E}

structure Correct (M : Matching E) (m : Nat) (v p : Fin n) : Prop where
  free : M.Free v → 2 ≤ A.sent m v p ∧
    ∀ k, M.Run v p k ↔ A.sent m v p + k ≤ m
  paired : ¬M.Free v → M.mate v = p → A.sent m v p = 1
  other : ¬M.Free v → M.mate v ≠ p → A.sent m v p = 0

theorem combine (hm : 0 < m) (hg : M.Good m) (h : Valid E v p)
    (ih : ∀ w, Side E v p w → A.Correct M m w v) :
    A.Correct M m v p := by
  have case1 (hok : M.Free v ∨ M.mate v = p) : 0 < A.sent m v p ∧
      ∀ k, M.Run v p k ↔ A.sent m v p + k ≤ m := by
    have zero (w) (hw : Side E v p w) (hn : ¬ M.Free w) : A.sent m w v = 0 := by
      apply (ih w hw).other hn
      intro he
      have e := M.reverse.mp he
      rcases hok with hf | hp
      · exact (A.ne hw.1) ((Eq.symm hf).trans e)
      · exact hw.2 (e.symm.trans hp)
    have pos (w) (hw : Side E v p w) : 0 < A.sent m w v ↔ M.Free w := by
      constructor
      · intro hp
        apply Classical.byContradiction
        intro hn
        have := zero w hw hn
        omega
      · intro hf
        have := ((ih w hw).free hf).1
        omega
    constructor
    · change 1 ≤ _
      refine (A.le_sent h).mpr ⟨hm,?_⟩
      intro w hw hp
      exact ((ih w hw).free ((pos w hw).mp hp)).1
    · intro k
      cases k with
      | zero => exact iff_of_true trivial (A.sent_le m v p)
      | succ k => exact A.step h pos (fun w hw hf => ((ih w hw).free hf).2 k)
  constructor
  · intro hf
    obtain ⟨hp,eq⟩ := case1 (Or.inl hf)
    refine ⟨?_,eq⟩
    have hn : ¬ A.sent m v p + (m-1) ≤ m := by
      intro he
      have hr := (eq (m-1)).mpr he
      exact (hg v).mp (M.runs A hr) hf
    omega
  · intro hn he
    obtain ⟨hp,eq⟩ := case1 (Or.inr he)
    have hr := M.skip_mate ((hg v).mpr hn)
    rw [he] at hr
    have := (eq _).mp hr
    omega
  · intro hn he
    have hw : Side E v p (M.mate v) := ⟨M.edge v hn,he⟩
    have nf : ¬ M.Free (M.mate v) := fun hf =>
      hn ((Eq.symm hf).trans (M.invol v))
    exact (A.zero hm h).mpr ⟨_,hw,(ih _ hw).paired nf (M.invol v)⟩

theorem correct_at (hm : 0 < m) (hg : M.Good m) (T : Rooting E r) (v : Fin n) :
    A.Correct M m v (T.parent v) := by
  have h : Valid E v (T.parent v) := by
    by_cases e : v = r
    · exact Or.inr (by rw [e,T.fixed])
    · exact Or.inl (T.parent_edge e)
  apply A.combine hm hg h
  intro w hw
  have hc := T.is_child.mpr hw
  have hh := correct_at hm hg T w
  rw [hc.2] at hh
  exact hh
termination_by T.height v
decreasing_by exact T.lower hc

theorem good_correct (hm : 0 < m) (hg : M.Good m) (h : Valid E v p) :
    A.Correct M m v p := by
  have hh := A.correct_at hm hg (A p) v
  have eq : (A p).parent v = p := by
    rcases h with he | rfl
    · exact (A p).parent_of_neighbor he
    · exact (A v).fixed
  rw [eq] at hh
  exact hh

theorem safe_of_good (hm : 0 < m) (hg : M.Good m) : A.Safe m := by
  intro v
  have h := A.good_correct hm hg (Or.inr (rfl : v = v))
  by_cases hf : M.Free v
  · have := (h.free hf).1
    omega
  · have := h.other hf hf
    omega

theorem natural_of_good (hm : 0 < m) (hg : M.Good m) : A.Natural m M := by
  intro v w he
  have h := A.good_correct hm hg (Or.inl (A.symmetric he))
  rw [M.reverse]
  constructor
  · intro e
    exact h.paired (fun hf => A.ne he (e.symm.trans hf)) e
  · intro eq
    apply Classical.byContradiction
    intro hn
    by_cases hf : M.Free w
    · have := (h.free hf).1
      omega
    · have := h.other hf hn
      omega

end Roots

/-- The second player wins iff such a matching exists. -/
theorem pairing_test (A : Roots E) (hm : 0 < m) :
    ¬ First E m ↔ ∃ M : Matching E, M.Good m := by
  rw [← A.safe_iff hm]
  constructor
  · intro hs
    obtain ⟨M,hM⟩ := A.matching_exists hm hs
    exact ⟨M,A.good_of_natural hm hs hM⟩
  · rintro ⟨M,hg⟩
    exact A.safe_of_good hm hg

theorem pairing_unique (A : Roots E) (hm : 0 < m)
    {M N : Matching E} (hM : M.Good m) (hN : N.Good m) :
    M.mate = N.mate := by
  have a := A.natural_of_good hm hM
  have b := A.natural_of_good hm hN
  funext v
  by_cases h : M.Free v
  · have h' := (A.natural_free N hm b).mpr ((A.natural_free M hm a).mp h)
    exact (show M.mate v = v from h).trans (Eq.symm h')
  · have e := M.edge v h
    exact ((b v _ e).mpr ((a v _ e).mp rfl)).symm

end
end Rooms
