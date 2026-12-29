import Wood

/-! Only one parent per vertex. Each offshoot without a mark gets charged once. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

namespace Roots
variable {V : Type} [Covered V] (F : Roots V) (A : SetOf V)

theorem links : mass A (F.along A)≤size A := by
  let B := fun x => F.live A x ∧ ¬A x
  have m : sub A (F.live A) := F.marked A
  have eq : size (F.live A)=size A+size B := split m
  have d : size B≤mass B (F.along A) := by
    have a : mass B (fun _ => 1)≤mass B (F.along A) := by
      apply mass_le
      intro x h
      have y := h.1
      rw [live] at y
      obtain ⟨i,e,u⟩ := y.resolve_left h.2
      exact pos.mpr ⟨i,e,u⟩
    rwa [mass_const,Nat.one_mul] at a
  let f := fun x => if F.live A x then 1 else 0
  have a := F.sum_children f
  have l : (fun x => mass (F.child x) f)=F.along A := by
    funext x; exact indicator (F.child x) (F.live A)
  have b : mass (all V) f=size (F.live A) := by
    rw [show mass (all V) f=mass (F.live A) (fun _ => 1) from of_all _ _,mass_const,Nat.one_mul]
  rw [l,b] at a
  have k := smaller (P:=F.live A) (Q:=all V) (fun _ _ => trivial) (F.along A)
  have s : mass (F.live A) (F.along A)=mass A (F.along A)+mass B (F.along A) :=
    mass_split m _
  omega

def bill (x : V) := mass (F.child x) (F.wt A)

theorem unmarked (x : V) (u : ¬F.live A x) : F.wt A x=1+F.bill A x := by
  rw [wt,if_neg u,F.scale,bill]
  apply congrArg (1+·)
  apply mass_same
  intro y b
  rw [wt,if_neg (fun h => u (F.above b h))]

theorem paid : mass A (F.bill A)+size A≤order V := by
  let T := F.live A
  let B := fun x => all V x ∧ ¬T x
  have a : sub T (all V) := fun _ _ => trivial
  have e : size T+size B=order V := (split a).symm
  have d : mass (all V) (F.bill A)=mass T (F.bill A)+mass B (F.bill A) := mass_split a _
  have f : mass (all V) (F.wt A)=size B+mass B (F.bill A) := by
    have t : mass T (F.wt A)=0 := zero_mass _ (fun x h => if_pos h)
    have l : mass B (F.wt A)=mass B (fun x => 1+F.bill A x) :=
      mass_same (fun x h => F.unmarked A x h.2)
    rw [mass_split a,t,Nat.zero_add]
    change mass B _=_
    rw [l,mass_add,mass_const,Nat.one_mul]
  have c : mass (all V) (F.bill A)≤mass (all V) (F.wt A) := F.sum_children _
  have r : size A≤size T := monotone (F.marked A)
  have s : mass A (F.bill A)≤mass T (F.bill A) := smaller (F.marked A) _
  omega

end Roots

end
end StoneValues.Linear.Wood
