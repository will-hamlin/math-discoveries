import Saturation
import Quiet

/-! Finite counting and simple graph conventions. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V W : Type} {P Q R : SetOf V} {f : V → W}

instance finCovered (n : Nat) : Covered (Fin n) :=
  ⟨List.finRange n,by simp⟩

instance plusCovered [Covered V] [Covered W] : Covered (Sum V W) where
  nodes := (Covered.nodes (V:=V)).map Sum.inl ++ (Covered.nodes (V:=W)).map Sum.inr
  all x := by cases x <;> simp [Covered.all]

def one (f : V → W) := ∀ i j, f i=f j → i=j
def push (f : V → W) (p : SetOf V) (x : W) := ∃ v, p v ∧ f v=x
def order (V : Type) [Covered V] := size (fun _ : V => True)
def Simple (E : Graph V) := (∀ x, ¬E x x) ∧ (∀ x y, E x y ↔ E y x)

theorem push_at (h : one f) (p : SetOf V) (x : V) : push f p (f x) ↔ p x :=
  ⟨fun ⟨i,a,e⟩ => h i x e ▸ a,fun a => ⟨x,a,rfl⟩⟩

theorem pushed (f : V → W) (x : V) : push f (single x)=single (f x) := by
  funext v
  apply propext
  constructor
  · rintro ⟨i,(e : i=x),eq⟩
    exact eq.symm.trans (congrArg _ e)
  · intro u; exact ⟨x,rfl,Eq.symm u⟩

theorem push_eq [Covered V] [Covered W] (h : one f) (p : SetOf V) :
    size (push f p)=size p := by
  have nd : ((elems p).map f).Nodup :=
    List.pairwise_map.mpr ((clean p).imp (fun {x y} a b => a (h x y b)))
  rw [same nd (by intro x; simp [push]),List.length_map]
  rfl

theorem order_fin (n : Nat) : order (Fin n)=n :=
  named id (fun _ _ a => a) (by simp)

variable [Covered V]

theorem order_plus (V W : Type) [Covered V] [Covered W] :
    order (Sum V W)=order V+order W := by
  have a := push_eq (f:=Sum.inl (β:=W)) (fun i j e => Sum.inl.inj e) (fun _ : V => True)
  have b := push_eq (f:=Sum.inr (α:=V)) (fun i j e => Sum.inr.inj e) (fun _ : W => True)
  unfold order
  rw [←a,←b]
  apply add
  · rintro x ⟨i,_,rfl⟩ ⟨j,_,e⟩; cases e
  · intro x; cases x <;> simp [push]

theorem split (h : sub P Q) :
    size Q=size P+size (fun x => Q x ∧ ¬P x) := by
  apply add (fun x a b => b.2 a)
  intro x
  by_cases a : P x
  · simp [a,h x a]
  · simp [a]

theorem union_le (h : ∀ x, R x → P x ∨ Q x) : size R≤size P+size Q := by
  let T := fun x => R x ∧ P x
  have a := split (P:=T) (Q:=R) (fun _ b => b.1)
  have b : size T≤size P := monotone (fun _ b => b.2)
  have c : size (fun x => R x ∧ ¬T x)≤size Q :=
    monotone (fun x t => (h x t.1).resolve_left (fun u => t.2 ⟨t.1,u⟩))
  omega

theorem vacant_count (p : SetOf V) : order V=size p+left p :=
  add (fun _ u v => v u) (fun x => by simp [vacant,Classical.em])

theorem left_one (v : V) : order V=1+left (single v) := by
  have s := vacant_count (single v)
  rwa [show size (single v)=1 from unit v] at s

def clique (V : Type) : Graph V := fun x y => x≠y

theorem simple_clique (V : Type) : Simple (clique V) := ⟨fun _ h => h rfl,fun _ _ => ne_comm⟩

theorem complete (x : V) : (clique V).score (single x)+1=order V := by
  have h : ∀ y, ¬(clique V).Hidden (single x) y :=
    fun _ z => z.2 ⟨x,rfl,fun c => z.1 c⟩
  rw [clear _ _ h,left_one x,Nat.add_comm]

end
end StoneValues.Linear
