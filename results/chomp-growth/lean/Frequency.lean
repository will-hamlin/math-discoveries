import Opening

/-!
The count in Brouwer, Horváth, Molnár-Sáska and Szabó (2005), §8.10.
The general count follows from the results in Sheiner's public
three-row Chomp project. See STATUS.md for the exact sources.
The theorem makes no assumption about consecutive columns.
-/

namespace Chomp
open scoped Classical

variable {p q r x t : Nat}

noncomputable def select (xs : List Nat) (A : Nat → Prop) :=
  xs.filter (fun x => decide (A x))

@[simp] theorem mem_select {xs : List Nat} {A : Nat → Prop} :
    x ∈ select xs A ↔ x ∈ xs ∧ A x := by
  simp [select]

theorem distinct_select {xs : List Nat} {A : Nat → Prop} (h : xs.Nodup) :
    (select xs A).Nodup := filter_distinct h _

theorem partition_count (xs : List Nat) (A B : Nat → Prop)
    (h : ∀ i ∈ xs, B i ↔ ¬ A i) :
    (select xs A).length + (select xs B).length = xs.length := by
  have e : select xs B = xs.filter (fun x => !decide (A x)) := by
    apply List.filter_congr
    intro i hi
    simp [h i hi]
  rw [e]
  exact split_count xs _

/-- Widths up to p at which cutting only the third row wins. -/
def WinsThird (p : Nat) : Prop := ∃ r < p, Losing p p r
noncomputable def widths (p : Nat) := select (interval 1 (p+1)) WinsThird

theorem outer_iff : Outer p ↔ WinsThird p := by
  constructor
  · rintro ⟨r, h⟩
    have lt := h.1
    exact ⟨r, lt, (start_iff (by omega) (Nat.le_of_lt lt)).mp h⟩
  · rintro ⟨r, lt, h⟩
    exact ⟨r, (start_iff (by omega) (Nat.le_of_lt lt)).mpr h⟩

/-- Which shorter second rows occur on a losing board of width p? -/
def Occurs (p q : Nat) : Prop := ∃ r ≤ q, Losing p q r

theorem column_criterion (h : WinsThird p) (lt : q < p) :
    Occurs p q ↔ p < D q := by
  have no := exclusive (outer_iff.mpr h)
  constructor
  · rintro ⟨r, hr, a⟩
    have e := (losing_iff (by omega) (Nat.le_of_lt lt) hr).mp a
    have m := diagonal_max hr
    have n : D q ≠ p := fun z => no ⟨q, z⟩
    omega
  · intro a
    rcases cover (Nat.le_refl q) lt a with ⟨t, ht, e⟩ | ⟨b, hb, e⟩
    · rw [Nat.min_eq_right (show t ≤ q by omega)] at e
      exact False.elim (no ⟨t, e⟩)
    · exact ⟨b, Nat.le_of_lt hb, board (Nat.le_of_lt hb) (Nat.le_of_lt lt) e⟩

theorem unique_occurrence {s : Nat} (hr : r ≤ q) (hs : s ≤ q) (lt : q < p)
    (a : Losing p q r) (b : Losing p q s) : r = s :=
  column_injective hr hs (((losing_iff (by omega) (Nat.le_of_lt lt) hr).mp a).trans
    ((losing_iff (by omega) (Nat.le_of_lt lt) hs).mp b).symm)

noncomputable def columns (p : Nat) := select (List.range p) (Occurs p)

noncomputable def witness (p q : Nat) : Nat :=
  if h : Occurs p q then Classical.choose h else 0

/-- An exact duplicate-free list of pairs (q,r) with q < p and [p,q,r] losing. -/
noncomputable def others (p : Nat) :=
  (columns p).map (fun q => (q, witness p q))

theorem others_distinct (p : Nat) : (others p).Nodup := by
  apply map_distinct (distinct_select List.nodup_range)
  intro i _ j _ h
  exact congrArg Prod.fst h

@[simp] theorem mem_others : (q,r) ∈ others p ↔ q < p ∧ r ≤ q ∧ Losing p q r := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    have b : i = q := congrArg Prod.fst e
    subst i
    have eq : witness p q = r := congrArg Prod.snd e
    obtain ⟨hq, a⟩ := mem_select.mp hi
    refine ⟨List.mem_range.mp hq, ?_⟩
    rw [← eq, witness, dif_pos a]
    exact Classical.choose_spec a
  · rintro ⟨lt, hr, a⟩
    have oc : Occurs p q := ⟨r, hr, a⟩
    have hw : witness p q ≤ q ∧ Losing p q (witness p q) := by
      rw [witness, dif_pos oc]
      exact Classical.choose_spec oc
    have e := unique_occurrence hw.1 hr lt hw.2 a
    exact List.mem_map.mpr ⟨q, mem_select.mpr ⟨List.mem_range.mpr lt, oc⟩, by simp [e]⟩

noncomputable def small (p : Nat) := select (List.range p) (fun q => D q ≤ p)
noncomputable def middleWidths (p : Nat) := select (interval 1 (p+1)) Middle

theorem middle_count (p : Nat) : (small p).length = (middleWidths p).length := by
  have distinct : ((small p).map D).Nodup :=
    map_distinct (distinct_select List.nodup_range) (fun _ _ _ _ => diagonal_injective)
  have eq : ∀ x, x ∈ (small p).map D ↔ x ∈ middleWidths p := by
    intro x
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have := diagonal_gt i
      have up := (mem_select.mp hi).2
      exact mem_select.mpr ⟨mem_interval.mpr ⟨by omega, by omega⟩, i, rfl⟩
    · intro h
      obtain ⟨hi, ⟨i, rfl⟩⟩ := mem_select.mp h
      have := diagonal_gt i
      have := mem_interval.mp hi
      exact List.mem_map.mpr ⟨i, mem_select.mpr ⟨List.mem_range.mpr (by omega), by omega⟩, rfl⟩
  have a := distinct.length_le_of_subset (show (small p).map D ⊆ middleWidths p from
    fun {x} => (eq x).mp)
  have b := (distinct_select (A := Middle) (distinct_interval 1 (p+1))).length_le_of_subset
    (show middleWidths p ⊆ (small p).map D from fun {x} => (eq x).mpr)
  simpa only [List.length_map] using Nat.le_antisymm a b

theorem width_partition (p : Nat) :
    (middleWidths p).length + (widths p).length = p := by
  have h := partition_count (interval 1 (p+1)) Middle WinsThird (by
    intro i hi
    have ip := mem_interval.mp hi
    rw [← outer_iff]
    exact ⟨exclusive, fun n => (openings (by omega : 0 < i)).resolve_right n⟩)
  rw [length_interval] at h
  simpa [middleWidths, widths] using h

/-- The nth width with a winning third-row opening occurs n times
in earlier columns. There is no bound on p. -/
theorem frequency (h : WinsThird p) : (others p).length = (widths p).length := by
  have a : (small p).length + (columns p).length = p := by
    have e := partition_count (List.range p) (fun q => D q ≤ p) (Occurs p) (by
      intro i hi
      rw [column_criterion h (List.mem_range.mp hi)]
      omega)
    simpa only [small, columns, List.length_range] using e
  rw [middle_count] at a
  have b := width_partition p
  rw [others, List.length_map]
  omega

/-- Direct statement about the game and a full characterization of
the object being counted. -/
theorem answer (p : Nat) (op : ∃ r < p, Losing p p r) :
    ∃ boards : List (Nat × Nat), boards.Nodup ∧
      (∀ q r, (q,r) ∈ boards ↔ q < p ∧ r ≤ q ∧ Losing p q r) ∧
      boards.length = (select (interval 1 (p+1))
        (fun x => ∃ r < x, Losing x x r)).length :=
  ⟨others p, others_distinct p, fun _ _ => mem_others, frequency op⟩

end Chomp
