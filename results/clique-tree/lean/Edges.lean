import TreeSolution

/-! Compare the same branch computed from different roots. -/
namespace Rooms
noncomputable section
variable {n m : Nat} {E : Graph n} {r s v w p : Fin n}

namespace Rooting
variable (T : Rooting E r)
include T

theorem symmetric (h : E v w) : E w v := by
  have := T.links v w
  rw [this] at h
  rw [T.links]
  exact h.symm

theorem no_loop (v : Fin n) : ¬ E v v := by
  intro h
  have : T.Child v v := by
    rcases (T.links v v).mp h with h | h <;> exact h
  have := T.lower this
  omega

theorem parent_edge {v : Fin n} (hv : v ≠ r) : E v (T.parent v) :=
  (T.links _ _).mpr (Or.inl ⟨hv,rfl⟩)

theorem is_child : T.Child v w ↔ E v w ∧ w ≠ T.parent v := by
  constructor
  · intro h
    refine ⟨(T.links _ _).mpr (Or.inr h),?_⟩
    intro he
    by_cases hv : v = r
    · have := T.fixed
      exact h.1 (he.trans (by rw [hv,this]))
    · have u := T.rises v hv
      have l := T.lower h
      rw [he] at l
      omega
  · rintro ⟨h,hn⟩
    rcases (T.links _ _).mp h with ⟨_,he⟩ | hh
    · exact False.elim (hn he.symm)
    · exact hh

theorem parent_of_neighbor (h : E v r) : T.parent v = r := by
  rcases (T.links _ _).mp h with h | h
  · exact h.2
  · exact False.elim (h.1 rfl)

theorem score_agrees (U : Rooting E s) (m : Nat) (v : Fin n)
    (he : T.parent v = U.parent v) : T.score m v = U.score m v := by
  rw [T.score_eq m v,U.score_eq m v]
  have same (w) : T.Child v w ↔ U.Child v w := by
    rw [T.is_child,U.is_child,he]
  apply bound_ext same
  intro w hw
  exact score_agrees U m w (hw.2.trans (((same w).mp hw).2.symm))
termination_by T.height v
decreasing_by exact T.lower hw

end Rooting

/-- A tree with a parent presentation at each possible opening. -/
abbrev Roots (E : Graph n) := ∀ r, Rooting E r

namespace Roots
variable (A : Roots E)

/-- A score sent from v toward p. For p = v it is the full score. -/
def sent (m : Nat) (v p : Fin n) := (A p).score m v

def Side (E : Graph n) (v p w : Fin n) := E v w ∧ w ≠ p
def Valid (E : Graph n) (v p : Fin n) := E v p ∨ v = p

include A

theorem symmetric (h : E v w) : E w v := (A w).symmetric h
theorem ne (h : E v w) : v ≠ w := by
  intro he
  exact (A w).no_loop w (he ▸ h)

theorem full (h : E v w) : Side E v v w := ⟨h,(A.ne h).symm⟩

theorem agree (T : Rooting E r) (m : Nat) (v : Fin n) :
    T.score m v = A.sent m v (T.parent v) := by
  apply T.score_agrees
  by_cases h : v = r
  · subst v
    rw [T.fixed,(A r).fixed]
  · exact ((A _).parent_of_neighbor (T.parent_edge h)).symm

theorem sent_le (m : Nat) (v p : Fin n) : A.sent m v p ≤ m := (A p).score_le _ _

theorem le_sent {k : Nat} (h : Valid E v p) : k ≤ A.sent m v p ↔
    k ≤ m ∧ ∀ w, Side E v p w → 0 < A.sent m w v → k < A.sent m w v := by
  have hp : (A p).parent v = p := by
    rcases h with h | rfl
    · exact (A p).parent_of_neighbor h
    · exact (A v).fixed
  have eq : A.sent m v p = bound m (Side E v p) (fun w => A.sent m w v) := by
    change (A p).score m v = _
    rw [(A p).score_eq]
    apply bound_ext
    · intro w
      rw [(A p).is_child,hp]
      exact Iff.rfl
    · intro w hw
      rw [A.agree (A p) m w,hw.2]
  rw [eq]
  exact le_bound

theorem monotone (m : Nat) (h : Valid E v p) : A.sent m v v ≤ A.sent m v p := by
  have hh := (A.le_sent (m := m) (v := v) (Or.inr rfl)).mp (Nat.le_refl _)
  exact (A.le_sent h).mpr ⟨hh.1,fun w hw => hh.2 w (A.full hw.1)⟩

theorem less (h : Valid E v p) (hw : Side E v p w) (hp : 0 < A.sent m w v) :
    A.sent m v p < A.sent m w v :=
  ((A.le_sent h).mp (Nat.le_refl _)).2 w hw hp

theorem tight (h : Valid E v p) (hlt : A.sent m v p < m) :
    ∃ w, Side E v p w ∧ A.sent m w v = A.sent m v p + 1 := by
  apply Classical.byContradiction
  intro hn
  have he : A.sent m v p + 1 ≤ A.sent m v p := by
    refine (A.le_sent h).mpr ⟨hlt,?_⟩
    intro w hw hp
    have hu := A.less h hw hp
    have neq : A.sent m w v ≠ A.sent m v p + 1 := fun e => hn ⟨w,hw,e⟩
    omega
  omega

theorem zero (hm : 0 < m) (h : Valid E v p) :
    A.sent m v p = 0 ↔ ∃ w, Side E v p w ∧ A.sent m w v = 1 := by
  constructor
  · intro he
    obtain ⟨w,hw,eq⟩ := A.tight h (by omega : A.sent m v p < m)
    exact ⟨w,hw,by omega⟩
  · rintro ⟨w,hw,eq⟩
    have := A.less h hw (by omega : 0 < A.sent m w v)
    omega

end Roots
end
end Rooms
