import Cycle

/-! All seat labels give the same outcome. The opening theorem already
establishes independence of the choice of room. -/
namespace Rings
open Rooms
variable {m n : Nat} {E : Graph n}
def swap (i j k : Fin m) : Fin m := if k=i then j else if k=j then i else k

theorem twice (i j k : Fin m) : swap i j (swap i j k) = k := by
  unfold swap
  grind

def relabel (i j : Fin m) (s : State n m) : State n m :=
  fun v k => s v (swap i j k)

theorem undo (i j : Fin m) (s : State n m) : relabel i j (relabel i j s) = s := by
  funext v k
  simp [relabel,twice]

theorem move_swap (i j : Fin m) {s t : State n m} (h : Move E s t) :
    Move E (relabel i j s) (relabel i j t) := by
  constructor
  · intro e
    apply h.1
    rw [← undo i j s,e,undo]
  intro v
  refine ⟨fun k => (h.2 v).1 _,?_⟩
  intro k hk hn
  obtain ⟨w,a,ha,r⟩ := (h.2 v).2 (swap i j k) hk hn
  refine ⟨w,swap i j a,by simpa [relabel,twice] using ha,?_⟩
  rcases r with ⟨eq,ne⟩|⟨adj,eq⟩
  · refine Or.inl ⟨eq,?_⟩
    intro he
    apply ne
    rw [he,twice]
  · right
    exact ⟨adj,by rw [←eq,twice]⟩

theorem loss_swap (i j : Fin m) (s : State n m) :
    Losing E s ↔ Losing E (relabel i j s) := by
  rw [Losing,Losing]
  constructor
  · intro h t g l
    have u := move_swap i j g
    rw [undo] at u
    apply h _ u
    rw [loss_swap i j _]
    rwa [undo]
  · intro h t g l
    exact h _ (move_swap i j g) ((loss_swap i j t).mp l)
termination_by remaining s
decreasing_by
  · simpa only [undo] using u.decrease
  · exact g.decrease

theorem starts_same (v w : Fin n) (i j : Fin m) :
    Losing (ring n) (start v i) ↔ Losing (ring n) (start w j) := by
  have e : relabel i j (start v i) = start v j := by
    funext u k
    simp only [relabel,start]
    have h : swap i j k = i ↔ k=j := by unfold swap; grind
    rw [h]
  rw [loss_swap i j,e,opening,opening]

theorem any_start (v : Fin n) (i : Fin m) :
    First (ring n) m ↔ Losing (ring n) (start v i) := by
  constructor
  · rintro ⟨w,j,h⟩
    exact (starts_same w v j i).mp h
  · exact fun h => ⟨v,i,h⟩

end Rings
