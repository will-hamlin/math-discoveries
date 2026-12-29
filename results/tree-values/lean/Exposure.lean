import Groups
import Arms
import Small

/-! After the hub has been taken, each branch vertex is available,
each unopened branch still shelters all its tips, and all other
vacancies are free. -/
namespace StoneValues.Trees
open Classical Node Graph Small
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p q : SetOf (Node l w)}

def closed (p : SetOf (Node l w)) :=
  p hub ∧ ∀ i j, p (tip i j) → p (branch i)

def loose (p : SetOf (Node l w)) : SetOf (Node l w)
  | hub | branch _ => False
  | sun i => ¬p (sun i)
  | tip i j => ¬p (tip i j) ∧ p (branch i)

def waiting (p : SetOf (Node l w)) (i : Fin n) := ¬p (branch i)
def countAt (p : SetOf (Node l w)) (m : Nat) := size (group w (waiting p) m)
def changedAt (p q : SetOf (Node l w)) (i : Fin n) :=
  waiting p i ∧ q (branch i)
def kept (p q : SetOf (Node l w)) (v : Node l w) := loose p v ∧ ¬q v

theorem avail_tip {i : Fin n} {j : Fin (w i)}
    (h : (link l w).Ready p (tip i j)) : p (branch i) := by
  obtain ⟨_,v,t,r⟩ := h
  exact ((tip_link _ _ _).mp r) ▸ t

theorem closes (c : closed p) (m : (link l w).Move p q) : closed q := by
  refine ⟨m.1 _ c.1,?_⟩
  intro i j h
  by_cases u : p (tip i j)
  · exact m.1 _ (c.2 i j u)
  · exact m.1 _ (avail_tip (m.2.2 _ h u))

theorem loose_free (c : closed p) : sub (loose p) ((link l w).Free p) := by
  intro x h
  cases x with
  | hub | branch => contradiction
  | sun i => exact sun_free c.1 i h
  | tip i j => exact tip_free h.2 j h.1

theorem site_cases (c : closed p) (v : Node l w) (r : (link l w).Ready p v) :
    loose p v ∨ ∃ i, v=branch i ∧ waiting p i := by
  cases v with
  | hub => exact (r.1 c.1).elim
  | branch i => exact .inr ⟨i,rfl,r.1⟩
  | sun i => exact .inl r.1
  | tip i j => exact .inl ⟨r.1,avail_tip r⟩

theorem counts (m : (link l w).Move p q) (r : Nat) :
    countAt p r=countAt q r+size (group w (changedAt p q) r) := by
  apply add
  · exact fun _ u v => u.1 v.1.2
  · intro i
    constructor
    · rintro ⟨e,h⟩
      by_cases t : q (branch i)
      · exact .inr ⟨⟨e,t⟩,h⟩
      · exact .inl ⟨t,h⟩
    · rintro (⟨z,v⟩|⟨z,v⟩)
      · exact ⟨fun h => z (m.1 _ h),v⟩
      · exact ⟨z.1,v⟩

theorem loose_count (c : closed p) (m : (link l w).Move p q) :
    size (loose q)=size (kept p q)+size (released l w (changedAt p q)) := by
  apply add
  · rintro v h ⟨i,c,⟨j,rfl⟩⟩
    exact c.1 h.1.2
  · intro v
    constructor
    · intro h
      cases v with
      | hub | branch => contradiction
      | sun i => exact .inl ⟨fun e => h (m.1 _ e),h⟩
      | tip i j =>
        by_cases e : p (branch i)
        · exact .inl ⟨⟨fun t => h.1 (m.1 _ t),e⟩,h.1⟩
        · exact .inr ⟨i,⟨e,h.2⟩,j,rfl⟩
    · rintro (⟨a,t⟩|⟨i,e,⟨j,rfl⟩⟩)
      · cases v with
        | hub | branch => contradiction
        | sun => exact t
        | tip => exact ⟨t,m.1 _ a.2⟩
      · refine ⟨?_,e.2⟩
        intro h
        by_cases u : p (tip i j)
        · exact e.1 (c.2 _ _ u)
        · exact e.1 (avail_tip (m.2.2 _ h u))

theorem project (c : closed p) (positive : ∀ i, 0<w i) (m : (link l w).Move p q)
    (cap : size (loose q)≤2) :
    ∃ r, possible (size (loose p)) (countAt p 1) (countAt p 2) r (countAt q 1) (countAt q 2) ∧
      size (loose q)=now (countAt p 1) (countAt p 2) r (countAt q 1) (countAt q 2) := by
  have high := loose_count c m
  have a := counts m 1
  have b := counts m 2
  have e := affordable l w (changedAt p q) (by omega)
  have r := price l w (changedAt p q) (fun i t => ⟨positive i,e i t⟩)
  have u := monotone (P:=kept p q) (Q:=loose p) (fun v h => h.1)
  refine ⟨size (kept p q),?_,by unfold now; omega⟩
  unfold possible
  obtain ⟨v,t,j⟩ := step_exists m
  rcases site_cases c v (m.2.2 _ t j) with l|⟨i,rfl,s⟩
  · have y := strict (P:=kept p q) (Q:=loose p) (fun _ h => h.1) (fun k => k.2 t) l
    omega
  · have f : changedAt p q i := ⟨s,t⟩
    have := positive i
    have := e i f
    have k : 0<size (group w (changedAt p q) (w i)) := pos.mpr ⟨i,f,rfl⟩
    have z : w i=1 ∨ w i=2 := by omega
    rcases z with h|h <;> rw [h] at k <;> omega

end
end StoneValues.Trees
