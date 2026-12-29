import Pairing

/-! Relate paths through free vertices to the room scores. -/
namespace Rooms.Roots
noncomputable section
variable {n m k : Nat} {E : Graph n} {v p w : Fin n}
variable (A : Roots E) {M : Matching E}

/-- Below v, positive child scores are exactly those on free vertices.
If the path criterion holds in those branches, it also holds at v. -/
theorem step (h : Valid E v p)
    (pos : ∀ w, Side E v p w → (0 < A.sent m w v ↔ M.Free w))
    (ih : ∀ w, Side E v p w → M.Free w → (M.Run w v k ↔ A.sent m w v + k ≤ m)) :
    M.Run v p (k+1) ↔ A.sent m v p + (k+1) ≤ m := by
  constructor
  · rintro ⟨w,hw,hf,hr⟩
    have := A.less h hw ((pos w hw).mpr hf)
    have := (ih w hw hf).mp hr
    omega
  · intro he
    obtain ⟨w,hw,hu⟩ := A.tight h (by omega : A.sent m v p < m)
    have hf := (pos w hw).mp (by omega)
    exact ⟨w,hw,hf,(ih w hw hf).mpr (by omega)⟩

theorem side_zero (hm : 0 < m) (hM : A.Natural m M) (h : Valid E v p)
    (hcov : ¬M.Free v) (hne : M.mate v ≠ p) : A.sent m v p = 0 := by
  have he := M.edge v hcov
  exact (A.zero hm h).mpr ⟨M.mate v,⟨he,hne⟩,(hM _ _ he).mp rfl⟩

theorem natural_pos (hm : 0 < m) (hM : A.Natural m M) (h : Valid E v p)
    (hv : 0 < A.sent m v p) (hw : Side E v p w) :
    0 < A.sent m w v ↔ M.Free w := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hn
    by_cases e : M.mate w = v
    · have hh := (hM v w hw.1).mp (M.reverse.mp e)
      have := A.less h hw hp
      omega
    · have := A.side_zero hm hM (Or.inl (A.symmetric hw.1)) hn e
      omega
  · intro hf
    have := (A.natural_free M hm hM).mp hf
    have := A.monotone m (Or.inl (A.symmetric hw.1))
    omega

theorem run_iff (hm : 0 < m) (hM : A.Natural m M) (h : Valid E v p)
    (hv : 0 < A.sent m v p) (k : Nat) :
    M.Run v p k ↔ A.sent m v p + k ≤ m := by
  induction k generalizing v p with
  | zero => exact iff_of_true trivial (A.sent_le m v p)
  | succ k ih =>
    have hp := fun w hw => A.natural_pos hm hM h hv (w := w) hw
    refine A.step h hp ?_
    intro w hw hf
    exact ih (Or.inl (A.symmetric hw.1)) ((hp w hw).mpr hf)

theorem good_of_natural (hm : 0 < m) (hs : A.Safe m)
    (hM : A.Natural m M) : M.Good m := by
  intro v
  constructor
  · intro hr hf
    have hn := (A.natural_free M hm hM).mp hf
    have hv := hs v
    have hx := (A.run_iff hm hM (Or.inr rfl)
      (Nat.pos_of_ne_zero hn) (m-1)).mp hr
    omega
  · intro hn
    have he := M.edge v hn
    have hu := (hM _ _ (A.symmetric he)).mp (M.invol v)
    apply M.runs A (p := M.mate v)
    exact (A.run_iff hm hM (Or.inl he) (by omega) (m-1)).mpr (by omega)

end
end Rooms.Roots
