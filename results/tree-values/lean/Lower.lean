import Packing
import Symmetry

/-! Any value k on a radius-two tree requires quadratically many
vertices. The bound has the same leading term as the construction. -/
namespace StoneValues.Trees
open Classical Graph Node
noncomputable section
variable {n l : Nat} {w : Fin n → Nat}

def arm (i : Fin n) (x : Node l w) := x=branch i ∨ ∃ j, x=tip i j

theorem arm_size (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    size (arm (l:=l) (w:=w) i)=1+w i := by
  let P : SetOf (Node l w) := fun x => x=branch i
  let Q : SetOf (Node l w) := fun x => ∃ j, x=tip i j
  have a : size Q=w i := named (fun j => tip i j)
    (by intro j k h; cases h; rfl) (by intro x; simp [Q,eq_comm])
  have u : size (arm (l:=l) (w:=w) i)=size P+size Q := by
    apply add _ (fun _ => Iff.rfl)
    rintro _ (f : _=branch i) ⟨_,g⟩
    cases f
    contradiction
  rw [u,a,show size P=1 from unit _]

theorem distinct_arms (i j : Fin n) (x : Node l w)
    (a : arm i x) (b : arm j x) : i=j := by
  rcases a with rfl|⟨r,rfl⟩ <;> rcases b with e|⟨t,e⟩ <;> cases e <;> rfl

theorem big_opening {z : Nat} (h : 2≤z) (s : (link l w).Starts z)
    (ne : (link l w).score (single hub)≠z) :
    ∃ i, 0<w i ∧ (link l w).score (single (branch i))=z := by
  obtain ⟨x,a⟩ := s
  cases x with
  | hub => exact False.elim (ne a)
  | sun i =>
    rw [only_at (y:=hub) (by simp) (fun v => sun_link v i)] at a
    split at a <;> omega
  | tip i j =>
    rw [only_at (y:=branch i) (by simp) (fun v => tip_link v i j)] at a
    split at a <;> omega
  | branch i =>
    refine ⟨i,?_,a⟩
    by_cases e : 0<w i
    · exact e
    have one (v : Node l w) : link l w (branch i) v ↔ v=hub := by
      rw [fork_link]
      exact ⟨fun u => u.resolve_right (by rintro ⟨j,_⟩; have := j.isLt; omega),Or.inl⟩
    rw [only_at (y:=hub) (by simp) one] at a
    split at a <;> omega

def skip (c i : Nat) := if i+2<c then i+2 else i+3

theorem many_good (l : Nat) (w : Fin n → Nat) {k : Nat} (a : (link l w).value=k)
    (G : SetOf (Fin n))
    (g : ∀ i, 0<w i → 2≤(link l w).score (single (branch i)) →
      (link l w).score (single (branch i))≠(link l w).score (single hub) → G i) :
    ∃ P : SetOf (Fin n), size P=k-3 ∧ (∀ i, P i → G i) ∧
      ∀ i j, P i → P j → w i=w j → i=j := by
  let c := (link l w).score (single hub)
  let need := fun i : Fin (k-3) => skip c i.val
  have small (i : Fin (k-3)) : 2≤need i ∧ need i<k ∧ c≠need i := by
    unfold need skip
    split <;> omega
  have takeOne (i : Fin (k-3)) : ∃ j, 0<w j ∧
      (link l w).score (single (branch j))=need i := by
    obtain ⟨low,hi,nc⟩ := small i
    exact big_opening low ((opening (link l w)).2 _ (by omega)) nc
  let f := fun i => choose (takeOne i)
  have ok (i) : 0<w (f i) ∧ (link l w).score (single (branch (f i)))=need i :=
    choose_spec (takeOne _)
  have diff (i j) (e : w (f i)=w (f j)) : i=j := by
    have x := twins l w _ _ e
    rw [(ok i).2,(ok j).2] at x
    unfold need skip at x
    split at x <;> split at x <;> omega
  let P := fun j => ∃ i, f i=j
  refine ⟨P,named f (fun i j h => diff i j (congrArg w h)) (fun _ => Iff.rfl),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    apply g _ (ok i).1
    · rw [(ok i).2]; exact (small i).1
    · rw [(ok i).2]; exact Ne.symm (small i).2.2
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
    exact congrArg f (diff i j h)

theorem many (l : Nat) (w : Fin n → Nat) {k : Nat} (a : (link l w).value=k) :
    ∃ P : SetOf (Fin n), size P=k-3 ∧ (∀ i, P i → 0<w i) ∧
      ∀ i j, P i → P j → w i=w j → i=j := by
  exact many_good l w a (fun i => 0<w i) (fun _ h _ _ => h)

theorem lower_bound (l : Nat) (w : Fin n → Nat) {k : Nat}
    (a : (link l w).value=k) (e : 3≤k) :
    (k-3)*k+2≤2*size (fun _ : Node l w => True) := by
  obtain ⟨P,b,c,d⟩ := many _ _ a
  let C := fun v : Node l w => ∃ i, P i ∧ arm i v
  have u : (k-3)*(k-3+3)≤2*size C := packing _
    w (arm_size l w) distinct_arms P b c d
  rw [show k-3+3=k by omega] at u
  have r : size C<size (fun _ : Node l w => True) := by
    apply strict (x:=hub) (fun _ _ => trivial) _ trivial
    rintro ⟨_,_,m⟩
    simp [arm] at m
  omega

end
end StoneValues.Trees
