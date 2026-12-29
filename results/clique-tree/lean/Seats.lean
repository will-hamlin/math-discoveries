import Std

/-! Counting finite sets of seats. The only imports are Lean and Std. -/
namespace Rooms
open Classical
noncomputable section

variable {α : Type} {m : Nat}

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_le {f g : α → Nat} (h : ∀ i, f i ≤ g i) (xs : List α) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simpa only [total_cons] using Nat.add_le_add (h x) ih

theorem total_lt {f g : α → Nat} (h : ∀ i, f i ≤ g i)
    {j : α} (hj : f j < g j) {xs : List α} (hmem : j ∈ xs) :
    total xs f < total xs g := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.add_lt_add_of_lt_of_le hj (total_le h xs)
    · exact Nat.add_lt_add_of_le_of_lt (h x) (ih hmem)

def mark (p : α → Prop) (i : α) : Nat := if p i then 1 else 0

theorem total_insert (p : α → Prop) {j : α} (hj : ¬p j) {xs : List α}
    (hn : xs.Nodup) :
    total xs (mark (fun i => p i ∨ i = j)) =
      total xs (mark p) + if j ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hn
    simp only [total_cons, ih hd]
    by_cases he : x = j
    · subst x
      simp [mark,hj,hx,Nat.add_comm]
    · have neq := Ne.symm he
      simp only [List.mem_cons,neq,false_or,mark,he,or_false,Nat.add_assoc]

abbrev SetOf (m : Nat) := Fin m → Prop
def number (p : SetOf m) := total (List.finRange m) (mark p)
def Below (p q : SetOf m) := ∀ i, p i → q i

theorem below_refl (p : SetOf m) : Below p p := fun _ h => h

theorem number_mono {p q : SetOf m} (h : Below p q) :
    number p ≤ number q := by
  apply total_le
  intro i
  by_cases hp : p i
  · simp [mark,hp,h i hp]
  · simp [mark,hp]

theorem number_strict {p q : SetOf m} (h : Below p q) (hne : p ≠ q) :
    number p < number q := by
  have ex : ∃ i, q i ∧ ¬p i := by
    apply Classical.byContradiction; intro he
    apply hne
    funext i
    exact propext ⟨h i,fun hq => by
      apply Classical.byContradiction; intro hp
      exact he ⟨i,hq,hp⟩⟩
  obtain ⟨j,hq,hp⟩ := ex
  refine total_lt ?_ ?_ (List.mem_finRange j)
  · intro i
    by_cases hi : p i
    · simp [mark,hi,h i hi]
    · simp [mark,hi]
  · simp [mark,hq,hp]

theorem all_count : number (fun _ : Fin m => True) = m := by
  have h (xs : List (Fin m)) : total xs (mark (fun _ => True)) = xs.length := by
    induction xs <;> simp_all [mark,Nat.add_comm]
  exact (h (List.finRange m)).trans List.length_finRange

theorem none_count : number (fun _ : Fin m => False) = 0 := by
  have h (xs : List (Fin m)) : total xs (mark (fun _ => False)) = 0 := by
    induction xs <;> simp_all [mark]
  exact h _

theorem number_le (p : SetOf m) : number p ≤ m := by
  exact Nat.le_trans (number_mono (p := p) (q := fun _ => True) (fun _ _ => trivial))
    (Nat.le_of_eq all_count)

theorem insert_count {p : SetOf m} {j : Fin m} (hj : ¬p j) :
    number (fun i => p i ∨ i = j) = number p + 1 := by
  unfold number
  rw [total_insert p hj (List.nodup_finRange _), if_pos (List.mem_finRange j)]

theorem singleton_count (j : Fin m) : number (fun i => i = j) = 1 := by
  simpa [none_count] using insert_count (p := fun _ => False) (j := j) (by simp)

theorem positive_iff {p : SetOf m} : 0 < number p ↔ ∃ i, p i := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have hp : p = fun _ => False := by
      funext i
      exact propext ⟨fun hi => hn ⟨i,hi⟩, False.elim⟩
    rw [hp,none_count] at h
    contradiction
  · rintro ⟨i,hi⟩
    change 1 ≤ number p
    rw [← singleton_count i]
    exact number_mono (fun j h => (show j = i from h).symm ▸ hi)

theorem sandwich {p q : SetOf m} (h : Below p q)
    {k : Nat} (lo : number p ≤ k) (hi : k ≤ number q) :
    ∃ s, Below p s ∧ Below s q ∧ number s = k := by
  by_cases he : number p = k
  · exact ⟨p,below_refl p,h,he⟩
  have ex : ∃ i, q i ∧ ¬p i := by
    apply Classical.byContradiction; intro hn
    have rev : Below q p := by
      intro i hq
      apply Classical.byContradiction; intro hp
      exact hn ⟨i,hq,hp⟩
    have := number_mono rev
    omega
  obtain ⟨j,hq,hp⟩ := ex
  let r := fun i => p i ∨ i = j
  have hr : number r = number p + 1 := insert_count hp
  have hsub : Below r q := by
    intro i h'
    rcases h' with h' | rfl
    · exact h i h'
    · exact hq
  obtain ⟨s,hl,hu,hs⟩ := sandwich hsub (k := k) (by omega) hi
  exact ⟨s,fun i hp => hl i (Or.inl hp),hu,hs⟩
termination_by k - number p
decreasing_by rw [insert_count hp]; omega

end
end Rooms
