import Sweep

/-! A parity test for the value r, including the value one with arbitrary independent hidden dots. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

theorem fresh_bound (a : Grouped E p r) (m : E.Move p q)
    (b : ¬sub (fresh p q) (E.Free p)) :
    r≤size (gains E p q) ∧ size (gains E p q)≤size (E.Free q) ∧
    size (E.Free q)≤E.score q := by
  obtain ⟨y,t⟩ := (active m).mp b
  exact ⟨many a m t,monotone (newly a.separate m),free_bound E q⟩

theorem below (a : Grouped E p r) (f : size (E.Free p)<r) :
    E.score p=size (E.Free p) := by
  apply quiet E p _ (fun _ h => h)
  intro q m b
  have := fresh_bound a m b
  omega

theorem lower_equal (a : Grouped E p r) (f : size (E.Free p)=r) :
    E.score p=r ↔ steps E p r%2=0 := by
  induction e : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have next_position {q} (t : Small E p q r) :
        E.score q=r ↔ steps E q r%2=0 :=
      ih _ (e ▸ lowers t.1) (persist a t.1) t.2.2 rfl
    constructor
    · intro l
      apply byContradiction; intro odd
      have v : 0<count E p r := by
        apply Nat.pos_of_ne_zero; intro z
        exact odd (by simp [steps,z])
      obtain ⟨q,t⟩ := (possible a).mp v
      have g := fewer a t.1 t.2.1
      have b := (next_position t).mpr (by omega)
      exact changes t.1 (b.trans l.symm)
    · intro even
      refine Eq.trans (quiet E p (E.Free p) (fun _ h => h) ?_) f
      intro q m b
      have v := fresh_bound a m b
      apply Nat.lt_of_not_ge; intro l
      have t : Small E p q r := ⟨m,by omega,by omega⟩
      have d := fewer a m t.2.1
      have u := (next_position t).mp (by omega)
      omega

theorem parity (a : Grouped E p r) :
    E.score p=r ↔ size (E.Free p)=r ∧ steps E p r%2=0 := by
  constructor
  · intro t
    have lo := free_bound E p
    have f : size (E.Free p)=r := by
      by_cases g : size (E.Free p)<r
      · have := below a g; omega
      · omega
    exact ⟨f,(lower_equal a f).mp t⟩
  · rintro ⟨f,l⟩; exact (lower_equal a f).mpr l

theorem one (a : Independent E p) :
    E.score p=1 ↔ size (E.Free p)=1 ∧ count E p 1%2=0 := by
  simpa [steps] using parity (singles a)

theorem none_free (a : Independent E p) : E.score p=0 ↔ size (E.Free p)=0 := by
  constructor
  · intro v; have := free_bound E p; omega
  · intro v; exact (below (singles a) (by omega)).trans v

theorem greater (a : Grouped E p r) (v : r≤size (E.Free p)) (odd : steps E p r%2=1) :
    r<E.score p := by
  have l := free_bound E p
  have e : E.score p≠r := fun g => by have := (parity a).mp g; omega
  omega

end
end StoneValues.HiddenGame
