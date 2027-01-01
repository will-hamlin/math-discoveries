import Std

/-! Elementary finite counting with lists, including the empty interval. -/
namespace Chomp

theorem greatest (A : Nat → Prop) (n : Nat) (h : ∃ i ≤ n, A i) :
    ∃ i ≤ n, A i ∧ ∀ j ≤ n, A j → j ≤ i := by
  classical
  induction n with
  | zero =>
    obtain ⟨i, hi, a⟩ := h
    exact ⟨i, hi, a, by intros; omega⟩
  | succ n ih =>
    by_cases a : A (n + 1)
    · exact ⟨n+1, by omega, a, by intros; omega⟩
    obtain ⟨k, hk, b⟩ := h
    have kn : k ≤ n := by
      by_cases e : k = n + 1
      · subst k; contradiction
      omega
    obtain ⟨i, hi, ai, m⟩ := ih ⟨k, kn, b⟩
    refine ⟨i, by omega, ai, fun j hj aj => m j ?_ aj⟩
    by_cases e : j = n + 1
    · subst j; contradiction
    omega

theorem max_index (g : Nat → Nat) (n : Nat) :
    ∃ i ≤ n, ∀ j ≤ n, g j ≤ g i := by
  induction n with
  | zero =>
    exact ⟨0, by omega, fun j hj => by rw [show j = 0 by omega]; omega⟩
  | succ n ih =>
    obtain ⟨i, hi, m⟩ := ih
    by_cases h : g i ≤ g (n + 1)
    · refine ⟨n+1, by omega, fun j hj => ?_⟩
      by_cases e : j = n + 1
      · rw [e]; omega
      exact Nat.le_trans (m j (by omega)) h
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases e : j = n + 1
      · rw [e]; omega
      exact m j (by omega)

theorem map_distinct {α β : Type} {xs : List α} {g : α → β}
    (nd : xs.Nodup) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i = j) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro h
    obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    have eq := inj i (by simp [hi]) a (by simp) e
    exact ha (eq ▸ hi)

theorem size_bound {α β : Type} {xs : List α} {ys : List β}
    (nd : xs.Nodup) (R : α → β → Prop)
    (exists_y : ∀ i ∈ xs, ∃ y ∈ ys, R i y)
    (unique_i : ∀ i ∈ xs, ∀ j ∈ xs, ∀ y ∈ ys, R i y → R j y → i = j) :
    xs.length ≤ ys.length := by
  classical
  cases xs with
  | nil => simp
  | cons x xs =>
    let l := x :: xs
    let g : α → β := fun i => if h : i ∈ l then (exists_y i h).choose
      else (exists_y x (by simp)).choose
    have hg : ∀ i ∈ l, g i ∈ ys ∧ R i (g i) := by
      intro i hi
      simp only [g, dif_pos hi]
      exact (exists_y i hi).choose_spec
    have hnd : (l.map g).Nodup := by
      apply map_distinct nd
      intro i hi j hj e
      exact unique_i i hi j hj (g i) (hg i hi).1 (hg i hi).2 (e.symm ▸ (hg j hj).2)
    have hs : l.map g ⊆ ys := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hg i hi).1
    have ans := hnd.length_le_of_subset hs
    rw [List.length_map] at ans
    exact ans

def interval (a b : Nat) := List.range' a (b - a)

@[simp] theorem length_interval (a b : Nat) : (interval a b).length = b - a := by
  simp [interval]

theorem distinct_interval (a b : Nat) : (interval a b).Nodup :=
  List.nodup_range' 1

@[simp] theorem mem_interval {i a b : Nat} :
    i ∈ interval a b ↔ a ≤ i ∧ i < b := by
  simp only [interval, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨j, hj, e⟩
    omega
  · intro h
    exact ⟨i-a, by omega, by omega⟩

theorem interval_bound {a b c d : Nat} (R : Nat → Nat → Prop)
    (incl : ∀ i, a ≤ i → i < b → ∃ y, c ≤ y ∧ y < d ∧ R i y)
    (inj : ∀ i j y, a ≤ i → i < b → a ≤ j → j < b → c ≤ y → y < d →
      R i y → R j y → i = j) :
    b - a ≤ d - c := by
  have h : (interval a b).length ≤ (interval c d).length := by
    apply size_bound (distinct_interval a b) R
    · intro i hi
      obtain ⟨l, u⟩ := mem_interval.mp hi
      obtain ⟨y, yl, yu, e⟩ := incl i l u
      exact ⟨y, mem_interval.mpr ⟨yl, yu⟩, e⟩
    · intro i hi j hj y hy
      obtain ⟨il, iu⟩ := mem_interval.mp hi
      obtain ⟨jl, ju⟩ := mem_interval.mp hj
      obtain ⟨yl, yu⟩ := mem_interval.mp hy
      exact inj i j y il iu jl ju yl yu
  simpa using h

theorem filter_distinct {α : Type} {xs : List α} (nd : xs.Nodup)
    (p : α → Bool) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => ha (List.mem_filter.mp h).1, ih hd⟩
    exact ih hd

theorem split_count {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  simpa only [List.length_append] using (List.filter_append_perm p xs).length_eq

end Chomp
