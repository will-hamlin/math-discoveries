import Seats

/-! LinkStones on a Cartesian product, with the original vertex-level rule. -/
namespace Rooms
open Classical
noncomputable section

abbrev Graph (n : Nat) := Fin n → Fin n → Prop
abbrev State (n m : Nat) := Fin n → SetOf m

variable {n m : Nat} {E : Graph n} {r : Fin n} {s t : State n m}

/-- In one room all distinct seats are adjacent. Between adjacent rooms
only equal seat labels are adjacent. -/
def Adj (E : Graph n) (v : Fin n) (i : Fin m) (w : Fin n) (j : Fin m) : Prop :=
  (v = w ∧ i ≠ j) ∨ (E v w ∧ i = j)

/-- A monotone update, possibly unchanged. All witnesses are in the old state. -/
def Grow (E : Graph n) (s t : State n m) : Prop :=
  ∀ v, Below (s v) (t v) ∧
    ∀ i, t v i → ¬s v i → ∃ w j, s w j ∧ Adj E v i w j

def Move (E : Graph n) (s t : State n m) : Prop := s ≠ t ∧ Grow E s t

def remaining (s : State n m) : Nat :=
  total (List.finRange n) fun v => m - number (s v)

theorem Move.decrease (h : Move E s t) : remaining t < remaining s := by
  have ex : ∃ v, s v ≠ t v := by
    apply Classical.byContradiction
    intro he
    exact h.1 (funext fun v => Classical.byContradiction (fun hn => he ⟨v,hn⟩))
  obtain ⟨v,hv⟩ := ex
  refine total_lt ?_ ?_ (List.mem_finRange v)
  · intro w
    have := number_mono (h.2 w).1
    omega
  · have := number_strict (h.2 v).1 hv
    have := number_le (t v)
    omega

/-- A position loses for the player about to move iff no move leaves a loss. -/
def Losing (E : Graph n) (s : State n m) : Prop :=
  ∀ t, Move E s t → ¬ Losing E t
termination_by remaining s
decreasing_by exact Move.decrease (by assumption)

def start (r : Fin n) (i : Fin m) : State n m := fun v j => v = r ∧ j = i

def First (E : Graph n) (m : Nat) : Prop := ∃ (v : Fin n) (i : Fin m), Losing E (start v i)

/-- Rooted tree presentation. Every vertex except the root has a parent
of strictly larger height. Exactly the parent-child edges occur. -/
structure Rooting (E : Graph n) (r : Fin n) where
  parent : Fin n → Fin n
  height : Fin n → Nat
  fixed : parent r = r
  rises : ∀ v, v ≠ r → height v < height (parent v)
  links : ∀ v w, E v w ↔ (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v)

namespace Rooting

variable (T : Rooting E r)

def Child (v w : Fin n) : Prop := w ≠ r ∧ T.parent w = v

theorem lower {v w : Fin n} (h : T.Child v w) : T.height w < T.height v := by
  rw [← h.2]
  exact T.rises w h.1

/-- Visited rooms form a connected set containing the opener. -/
def Active (s : State n m) : Prop :=
  0 < number (s r) ∧ ∀ v, 0 < number (s v) → 0 < number (s (T.parent v))

theorem at_start (i : Fin m) : T.Active (start r i) := by
  have hr : number (start r i r) = 1 := by
    have eq : start r i r = fun j => j = i := by funext j; simp [start]
    rw [eq, singleton_count]
  refine ⟨by omega,?_⟩
  intro v hv
  obtain ⟨j,hj⟩ := positive_iff.mp hv
  rw [hj.1,T.fixed]
  omega

/-- All available seats in a room, including its old stones. -/
def allowed (s : State n m) (v : Fin n) : SetOf m :=
  if 0 < number (s v) then fun _ => True else s (T.parent v)

theorem old_allowed (s : State n m) (v : Fin n) : Below (s v) (T.allowed s v) := by
  intro i hi
  have : 0 < number (s v) := positive_iff.mpr ⟨i,hi⟩
  simp [allowed,this]

/-- The count restriction for a new room follows from adjacency. A fresh
stone cannot make a second stone available on the same turn. -/
theorem grow_iff (hs : T.Active s) :
    Grow E s t ↔ ∀ v, Below (s v) (t v) ∧ Below (t v) (T.allowed s v) := by
  constructor
  · intro h v
    refine ⟨(h v).1,?_⟩
    intro i hit
    unfold allowed
    split
    · trivial
    next hempty =>
      have hi : ¬s v i := fun h' => hempty (positive_iff.mpr ⟨i,h'⟩)
      obtain ⟨w,j,hj,hnear⟩ := (h v).2 i hit hi
      have hw : 0 < number (s w) := positive_iff.mpr ⟨j,hj⟩
      rcases hnear with ⟨rfl,_⟩ | ⟨he,rfl⟩
      · exact False.elim (hempty hw)
      · rcases (T.links v w).mp he with ⟨_,hp⟩ | ⟨_,hp⟩
        · rw [hp]
          exact hj
        · have hv := hs.2 w hw
          rw [hp] at hv
          exact False.elim (hempty hv)
  · intro h v
    refine ⟨(h v).1,?_⟩
    intro i hit hi
    by_cases hv : 0 < number (s v)
    · obtain ⟨j,hj⟩ := positive_iff.mp hv
      exact ⟨v,j,hj,Or.inl ⟨rfl,fun he => hi (he.symm ▸ hj)⟩⟩
    · have hne : v ≠ r := fun he => hv (he.symm ▸ hs.1)
      have hp := (h v).2 i hit
      rw [allowed,if_neg hv] at hp
      exact ⟨T.parent v,i,hp,Or.inr ⟨(T.links _ _).mpr (Or.inl ⟨hne,rfl⟩),rfl⟩⟩

theorem active_grow (hs : T.Active s) (h : Grow E s t) : T.Active t := by
  have mono (v) := number_mono (h v).1
  refine ⟨Nat.lt_of_lt_of_le hs.1 (mono _),?_⟩
  intro v hv
  apply Nat.lt_of_lt_of_le _ (mono _)
  by_cases h' : 0 < number (s v)
  · exact hs.2 v h'
  · have hp := number_mono (((T.grow_iff hs).mp h v).2)
    rw [allowed,if_neg h'] at hp
    exact Nat.lt_of_lt_of_le hv hp

end Rooting
end
end Rooms
