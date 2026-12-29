import Join

/-! Two cliques of selectors and reserve vertices, plus independent dots. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

abbrev Board (t b d : Nat) := Sum (Fin t) (Sum (Fin b) (Fin d))
def pickA {t b d : Nat} (i : Fin t) : Board t b d := .inl i
def pool {t b d : Nat} (x : Fin b) : Board t b d := .inr (.inl x)
def bank {t b d : Nat} (y : Fin d) : Board t b d := .inr (.inr y)

structure Data (t b d : Nat) where
  H : Fin t → SetOf (Fin b)
  R : Fin t → SetOf (Fin d)

def meet {V : Type} (P Q : SetOf V) := fun x => P x ∧ Q x

namespace Data
variable {t b d : Nat}

def E (M : Data t b d) : Graph (Board t b d)
  | .inl i,.inl j => i≠j
  | .inl i,.inr (.inl x) | .inr (.inl x),.inl i => ¬M.H i x
  | .inl i,.inr (.inr y) | .inr (.inr y),.inl i => ¬M.R i y
  | .inr (.inr x),.inr (.inr y) => x≠y
  | _,_ => False

/-- Conditions on the lists of omitted neighbors. -/
structure Good (M : Data t b d) (m k : Nat) : Prop where
  many : 2≤m
  ok : m+t≤k
  enough : b≤m+m
  allowed : k<b ∨ b+t≤k
  pad : t+b+d≠k+1
  large : b+1≤d
  pool_live : ∀ x, ∃ i, ¬M.H i x
  bank_live : ∀ y, ∃ i, ¬M.R i y
  ready : ∀ i, ∃ y, ¬M.R i y
  count : ∀ i, size (M.H i)+(m+i.val)=b
  plenty : ∀ i, size (M.H i)≤size (M.R i)
  leave : ∀ i, m+i.val<size (M.H i)+size (M.R i)
  overlaps : ∀ i j, i≠j →
    2*size (meet (M.H i) (M.H j))+size (meet (M.R i) (M.R j))≤size (M.H i)

theorem simple (M : Data t b d) : Simple M.E := by
  constructor
  · rintro (_|(_|_)) <;> simp [E]
  · rintro (_|(_|_)) (_|(_|_)) <;> first | rfl | exact ne_comm

theorem volume (t b d : Nat) : order (Board t b d)=t+b+d := by
  unfold Board
  rw [order_plus,order_plus,order_fin,order_fin,order_fin,Nat.add_assoc]

def Bs (P : SetOf (Fin b)) : SetOf (Board t b d) := push pool P
def Ds (P : SetOf (Fin d)) : SetOf (Board t b d) := push bank P
def As (P : SetOf (Fin t)) : SetOf (Board t b d) := push pickA P

theorem sizeB (t d : Nat) (P : SetOf (Fin b)) : size (Bs (t:=t) (d:=d) P)=size P :=
  push_eq (by intro i j e; simpa [pool] using e) _

theorem sizeD (t b : Nat) (P : SetOf (Fin d)) : size (Ds (t:=t) (b:=b) P)=size P :=
  push_eq (by intro i j e; simpa [bank] using e) _

theorem sizeA (b d : Nat) (P : SetOf (Fin t)) : size (As (b:=b) (d:=d) P)=size P :=
  push_eq (by intro i j e; simpa [pickA] using e) _

theorem splitBD (t : Nat) (P : SetOf (Fin b)) (Q : SetOf (Fin d)) :
    size (fun v : Board t b d => Bs P v ∨ Ds Q v)=size P+size Q := by
  rw [←sizeB t d P,←sizeD t b Q]
  apply add _ (fun _ => Iff.rfl)
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,z⟩; cases z

theorem complement {n : Nat} (P : SetOf (Fin n)) :
    size P+size (fun x => ¬P x)=n := by
  have a := vacant_count P
  rw [order_fin] at a
  exact a.symm

end Data

end
end StoneValues.Linear
