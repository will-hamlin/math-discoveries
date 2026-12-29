import Lower
import Select
import Strict

/-! Opening a branch. All tips of this branch are free. The center
may be taken with any number of them. -/
namespace StoneValues.Trees
open Classical Graph Node Small
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p : SetOf (Node l w)}

def times (w : Fin n → Nat) (d : Nat) := size (fun i => w i=d)
def around (l : Nat) (w : Fin n → Nat) (i : Fin n) (p : SetOf (Node l w)) :=
  (link l w).Move (single (branch i)) p ∧ p hub

def sweep (l : Nat) (w : Fin n → Nat) (i : Fin n) (v : Node l w) := v=hub ∨ arm i v
def pairOnly (l : Nat) (w : Fin n → Nat) (i : Fin n) (v : Node l w) := v=hub ∨ v=branch i

theorem hub_codes (l : Nat) (w : Fin n → Nat) (h : ∀ i, 0<w i) {z : Nat} (u : z≤2) :
    (link l w).score (single hub)=z ↔ low l (times w 1) (times w 2) z := by
  have c : closed (single (hub : Node l w)) := ⟨rfl,by simp [single]⟩
  have s : size (loose (single (hub : Node l w)))=l := by
    apply named (fun i => sun i)
    · intro i j e; cases e; rfl
    · intro x; cases x <;> simp [loose,single]
  rw [limits _ c h z u,s]
  unfold countAt group waiting times
  simp [single]

theorem allowed (i : Fin n) (h : p (branch i)) (s : p hub)
    (x : ∀ v, p v → sweep l w i v) : around l w i p := by
  refine ⟨⟨?_,?_,?_⟩,s⟩
  · intro v t
    exact (show v=branch i from t) ▸ h
  · intro e
    have t : single (branch i) hub := e.symm ▸ s
    contradiction
  · intro v u b
    exact ⟨b,branch i,rfl,((simple l w).2 _ _).mp
      ((fork_link v i).mpr (by
        rcases x v u with f|g|e
        · exact .inl f
        · exact (b g).elim
        · exact .inr e))⟩

theorem takeAll (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    around l w i (sweep l w i) := allowed i (.inr (.inl rfl)) (.inl rfl) (fun _ t => t)

theorem takeNone (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    around l w i (pairOnly l w i) :=
  allowed i (.inr rfl) (.inl rfl) (fun _ t => t.elim Or.inl (fun e => .inr (.inl e)))

theorem restricted (i : Fin n) (m : around l w i p) : sub p (sweep l w i) := by
  intro v t
  by_cases e : v=branch i
  · exact .inr (.inl e)
  obtain ⟨y,(s : y=branch i),u⟩ := (m.1.2.2 v t e).2
  subst y
  rcases (fork_link v i).mp (((simple l w).2 _ _).mp u) with f|f
  · exact .inl f
  · exact .inr (.inr f)

theorem reply_closed (i : Fin n) (m : around l w i p) : closed p := by
  refine ⟨m.2,?_⟩
  intro j v u
  have e : j=i := distinct_arms j i (tip j v) (.inr ⟨v,rfl⟩)
    ((restricted i m _ u).resolve_left (by simp))
  subst j
  exact m.1.1 _ rfl

theorem waiting_rest (i : Fin n) (m : around l w i p) (j : Fin n) :
    p (branch j) ↔ j=i := by
  constructor
  · intro h
    exact distinct_arms j i (branch j) (.inl rfl) ((restricted i m _ h).resolve_left (by simp))
  · rintro rfl
    exact m.1.1 _ rfl

theorem reply_count (i : Fin n) (m : around l w i p) (d : Nat) :
    countAt p d=times w d-(if w i=d then 1 else 0) := by
  have e : group w (waiting p) d=fun j => w j=d ∧ j≠i := by
    funext j
    simp [group,waiting,waiting_rest i m,and_comm]
  rw [countAt,e]
  by_cases t : w i=d
  · have u := remove_size (P:=fun j => w j=d) t
    unfold times
    rw [if_pos t]
    omega
  · have h : (fun j => w j=d ∧ j≠i)=(fun j => w j=d) := by
      funext j
      exact propext ⟨And.left,fun a => ⟨a,by rintro rfl; exact t a⟩⟩
    rw [h,if_neg t,Nat.sub_zero]
    rfl

theorem reply_sites (i : Fin n) (m : around l w i p) :
    size (loose p)=l+size (tips i p) := by
  let s : SetOf (Node l w) := fun v => ∃ j, v=sun j
  have u : size s=l :=
    named (fun j => sun j) (by intro j k e; cases e; rfl) (by intro v; simp [s,eq_comm])
  have h : size (loose p)=size s+size (tips i p) := by
    apply add
    · rintro v ⟨_,rfl⟩ ⟨_,_,e⟩
      contradiction
    · intro v
      cases v with
      | hub | branch => simp [loose,tips,s]
      | sun j =>
        have no : ¬p (sun j) := by intro t; simpa [sweep,arm] using restricted i m _ t
        simp [loose,s,tips,no]
      | tip j z =>
        by_cases e : j=i
        · subst j; simp [loose,s,tips,waiting_rest i m]
        · simp [loose,s,tips,waiting_rest i m,e]
  rw [h,u]

def restCount (w : Fin n → Nat) (i : Fin n) (d : Nat) :=
  times w d-(if w i=d then 1 else 0)

theorem reply_low (h : ∀ i, 0<w i) (i : Fin n) (m : around l w i p)
    {z : Nat} (u : z≤2) :
    (link l w).score p=z ↔
      low (l+size (tips i p)) (restCount w i 1) (restCount w i 2) z := by
  rw [limits p (reply_closed i m) h z u,reply_sites i m,reply_count i m,reply_count i m]
  rfl

theorem sweep_low (l : Nat) (h : ∀ i, 0<w i) (i : Fin n)
    {z : Nat} (u : z≤2) :
    (link l w).score (sweep l w i)=z ↔ low l (restCount w i 1) (restCount w i 2) z := by
  have t : size (tips i (sweep l w i))=0 := by
    apply zero.mpr
    rintro v ⟨e,j,rfl⟩
    exact e (.inr (.inr ⟨j,rfl⟩))
  rw [reply_low h i (takeAll _ _ _) u,t,Nat.add_zero]

end
end StoneValues.Trees
