import Std

/-! Small finite sets. A cover need not be duplicate free. -/
namespace StoneValues
open Classical
noncomputable section

class Covered (V : Type) where
  nodes : List V
  all : ∀ x, x ∈ nodes

abbrev SetOf (V : Type) := V → Prop
variable {V : Type} {P Q R : SetOf V}

def sub (P Q : SetOf V) : Prop := ∀ x, P x → Q x

def prune : List V → List V
  | [] => []
  | x::xs => if x ∈ xs then prune xs else x::prune xs

@[simp] theorem prune_mem (x : V) (xs : List V) : x ∈ prune xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [prune]
  | cons y ys ih =>
    rw [prune]
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun t => t.elim (fun e => e ▸ h) id⟩
    · simp [ih]

theorem prune_ok (xs : List V) : (prune xs).Nodup := by
  induction xs with
  | nil => simp [prune]
  | cons y ys ih =>
    rw [prune]
    split
    · exact ih
    · next h => simp [h,ih]

variable [Covered V]
def elems (P : SetOf V) := (prune (Covered.nodes (V:=V))).filter fun x => decide (P x)
def size (P : SetOf V) := (elems P).length

@[simp] theorem inside {x : V} : x ∈ elems P ↔ P x := by
  simp [elems,Covered.all x]

theorem clean (P : SetOf V) : (elems P).Nodup :=
  List.Pairwise.filter _ (prune_ok _)

theorem same {xs : List V} (nx : xs.Nodup) (h : ∀ v, v ∈ xs ↔ P v) :
    size P=xs.length := by
  apply List.Perm.length_eq
  exact (List.perm_ext_iff_of_nodup (clean _) nx).mpr
    (fun v => inside.trans (h v).symm)

theorem monotone (h : sub P Q) : size P≤size Q :=
  (clean P).length_le_of_subset (fun {x} e => inside.mpr (h x (inside.mp e)))

theorem add (nd : ∀ x, P x → ¬Q x) (both : ∀ x, R x ↔ P x ∨ Q x) :
    size R=size P+size Q := by
  have f : (elems P ++ elems Q).Nodup := by
    refine List.nodup_append.mpr ⟨clean _,clean _,?_⟩
    rintro x a y b rfl
    exact nd _ (inside.mp a) (inside.mp b)
  rw [same (P:=R) f (by simp [both]),List.length_append]
  rfl

theorem unit (x : V) : size (fun v => v=x)=1 :=
  same (xs:=[x]) (by simp) (by simp)

theorem plus (x : V) (h : ¬P x) :
    size (fun v => P v ∨ v=x)=size P+1 := by
  rw [←unit x]
  apply add _ (fun _ => Iff.rfl)
  rintro y a rfl
  exact h a

theorem strict (h : sub P Q) {x : V} (p : ¬P x) (q : Q x) : size P<size Q := by
  rw [Nat.lt_iff_add_one_le,←plus x p]
  exact monotone (fun v r => r.elim (h v) (fun e => e ▸ q))

theorem pos : 0<size P ↔ ∃ x, P x := by
  constructor
  · intro e
    have l : elems P ≠ [] := by
      intro f
      simp [size,f] at e
    obtain ⟨x,a⟩ := List.exists_mem_of_ne_nil _ l
    exact ⟨x,inside.mp a⟩
  · rintro ⟨x,h⟩
    have a := monotone (P:=fun v => v=x) (Q:=P) (by rintro v rfl; exact h)
    rw [unit] at a
    exact a

theorem zero : size P=0 ↔ ∀ x, ¬P x := by
  rw [←Nat.le_zero,←Nat.not_lt,pos,not_exists]

theorem pick {n : Nat} (h : n≤size P) : ∃ Q, sub Q P ∧ size Q=n := by
  let xs := (elems P).take n
  have c : xs.Nodup := (clean _).sublist (List.take_sublist _ _)
  refine ⟨fun x => x ∈ xs,fun x hx => inside.mp (List.take_subset _ _ hx),?_⟩
  rw [same c (fun _ => Iff.rfl)]
  exact List.length_take.trans (Nat.min_eq_left h)

theorem named {n : Nat} (f : Fin n → V)
    (inj : ∀ i j, f i=f j → i=j)
    (rng : ∀ x, P x ↔ ∃ i, f i=x) : size P=n := by
  have u : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun {i j} e h => e (inj i j h))
  rw [same u (by simp [rng])]
  simp

theorem at_least {n : Nat} (f : Fin n → V)
    (inj : ∀ i j, f i=f j → i=j) (h : ∀ i, P (f i)) : n≤size P := by
  have a : size (fun x => ∃ i, f i=x)=n := named f inj (fun _ => Iff.rfl)
  exact a ▸ monotone (P:=fun x => ∃ i, f i=x) (Q:=P)
      (by rintro x ⟨i,rfl⟩; exact h i)

end
end StoneValues
