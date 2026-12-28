import Rows

namespace Stairs
open Multiset
open scoped Classical

/-- Height of a column, for either the left or right diagram. -/
def height (x : Rows) (i : ℕ) : ℕ :=
  x.countP (fun j => j % 2 = i % 2 ∧ i ≤ j)

@[simp] theorem height_add (x y : Rows) (i) :
    height (x+y) i = height x i + height y i := by simp [height]

theorem height_one (i j : ℕ) :
    height {j} i = if j % 2 = i % 2 ∧ i ≤ j then 1 else 0 := by
  unfold height
  change Multiset.countP _ (j ::ₘ 0) = _
  rw [countP_cons]
  simp

theorem height_step (i j : ℕ) :
    height {j} i = height (old j) i + if i = j then 1 else 0 := by
  rw [height_one]
  by_cases h : j < 2
  · have hz : height 0 i = 0 := rfl
    rw [old, if_pos h, hz]
    split_ifs <;> omega
  · rw [old, if_neg h, height_one]
    split_ifs <;> omega

theorem height_adds {x y : Rows} {j : ℕ} (e : x + {j} = y + old j) (i : ℕ) :
    height y i = height x i + if i = j then 1 else 0 := by
  have t := congrArg (fun p => height p i) e
  simp only [height_add, height_step] at t
  omega

/-- Two different upper diagrams determine their common lower diagram. -/
theorem bottom_unique {x y a b : Rows} (hne : x ≠ y) (ha : adds a x) (ha' : adds a y)
    (hb : adds b x) (hb' : adds b y) : a = b := by
  obtain ⟨i,ei⟩ := ha
  obtain ⟨j,ej⟩ := ha'
  obtain ⟨k,ek⟩ := hb
  obtain ⟨l,el⟩ := hb'
  have hij : i ≠ j := by
    rintro rfl
    exact hne (add_right_cancel (ei.symm.trans ej))
  have eik : i = k := by
    have t1 := height_adds ei i
    have t2 := height_adds ej i
    have t3 := height_adds ek i
    have t4 := height_adds el i
    by_contra hik
    rw [if_pos rfl] at t1
    rw [if_neg hij] at t2
    rw [if_neg hik] at t3
    have : height b i ≤ height y i := by rw [t4]; omega
    omega
  subst k
  exact add_right_cancel (ei.trans ek.symm)

theorem core_bound {x y : Rows} {i : ℕ} (e : x + {i} = y + old i) :
    core y ≤ core x + {i} := by
  rw [Multiset.le_iff_subset (core_nd _)]
  intro j hj
  have h : j ∈ y + old i := mem_add.mpr (.inl (mem_core.mp hj))
  rw [← e] at h
  simpa using h

theorem score_adds {x y : Rows} (e : adds x y) : score y ≤ score x + 1 := by
  obtain ⟨i,h⟩ := e
  simpa only [card_core, card_add, card_singleton] using card_le_card (core_bound h)

theorem new_row {x y : Rows} {i : ℕ} (e : x + {i} = y + old i)
    (h : score y = score x + 1) :
    core y = core x + {i} ∧ copies x = copies y + old i := by
  have t := eq_of_le_of_card_le (core_bound e) (by simp [h])
  refine ⟨t, ?_⟩
  apply add_left_cancel (a := core y)
  calc
    _ = core x + copies x + {i} := by rw [t]; ac_rfl
    _ = _ := by rw [parts, e, ← add_assoc, parts]

theorem preserved {x y : Rows} {i : ℕ} (e : x + {i} = y + old i)
    (h : score y = score x) :
    (core x = core y ∧ copies x + {i} = copies y + old i) ∨
    (copies x = copies y ∧ core x + {i} = core y + old i ∧ 2 ≤ i) := by
  by_cases he : core x = core y
  · left
    refine ⟨he, ?_⟩
    apply add_left_cancel (a := core x)
    rw [← add_assoc, ← add_assoc, parts, he, parts, e]
  right
  have hx : ¬core x ≤ core y :=
    fun hl => he (eq_of_le_of_card_le hl (by simp [h]))
  rw [Multiset.le_iff_subset (core_nd _)] at hx
  have hy : ∃ j, j ∈ core x ∧ j ∉ core y := by
    by_contra! bad
    exact hx (fun {_} t => bad _ t)
  obtain ⟨j,hj,hjy⟩ := hy
  have hjold : j ∈ old i := by
    have hj1 : j ∈ x + {i} := mem_add.mpr (.inl (mem_core.mp hj))
    rw [e] at hj1
    exact (mem_add.mp hj1).resolve_left (mt mem_core.mpr hjy)
  have hi : 2 ≤ i := by
    by_contra! t
    simp [old,t] at hjold
  have ho : old i = {j} := by
    unfold old at hjold ⊢
    rw [if_neg (by omega)] at hjold ⊢
    rw [mem_singleton] at hjold
    rw [hjold]
  have z : core y + old i = core x + {i} := by
    rw [ho]
    apply eq_of_le_of_card_le _ (by simp [h])
    rw [Multiset.le_iff_subset]
    · intro n hn
      rcases mem_add.mp hn with hn|hn
      · exact Multiset.subset_of_le (core_bound e) hn
      · rw [mem_singleton] at hn
        exact mem_add.mpr (.inl (hn.symm ▸ hj))
    · rw [add_comm, singleton_add, nodup_cons]
      exact ⟨hjy, core_nd _⟩
  refine ⟨?_, z.symm, hi⟩
  apply add_left_cancel (a := core y + old i)
  calc
    _ = core x + copies x + {i} := by rw [z]; ac_rfl
    _ = core y + copies y + old i := by rw [parts, parts, e]
    _ = _ := by ac_rfl

theorem assemble_core {x y : Rows} (h : adds (core x) (core y))
    (he : copies x = copies y) : adds x y := by
  obtain ⟨i,h⟩ := h
  refine ⟨i, ?_⟩
  calc
    x + {i} = core x + {i} + copies x := by rw [add_right_comm, parts]
    _ = core y + old i + copies y := by rw [h, he]
    _ = y + old i := by rw [add_right_comm, parts]

theorem assemble_copies {x y : Rows} (h : adds (copies x) (copies y))
    (he : core x = core y) : adds x y := by
  obtain ⟨i,h⟩ := h
  refine ⟨i, ?_⟩
  calc
    x + {i} = core x + (copies x + {i}) := by rw [← add_assoc, parts]
    _ = core y + (copies y + old i) := by rw [h, he]
    _ = y + old i := by rw [← add_assoc, parts]

end Stairs

