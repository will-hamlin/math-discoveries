import Sets

/-! Elementary sums over the finite vertex sets. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V W : Type} {xs ys : List V} {f g : V → Nat}

def total (xs : List V) (f : V → Nat) := (xs.map f).sum

@[simp] theorem tn (f : V → Nat) : total [] f=0 := rfl
@[simp] theorem tc (x : V) (xs : List V) (f : V → Nat) :
    total (x::xs) f=f x+total xs f := by simp [total]

theorem t_plus (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs <;> simp_all <;> omega

theorem t_mul (xs : List V) (n : Nat) (f : V → Nat) :
    total xs (fun x => n*f x)=n*total xs f := by
  induction xs <;> simp_all [Nat.mul_add]

theorem t_const (xs : List V) (n : Nat) :
    total xs (fun _ => n)=n*xs.length := by
  induction xs <;> simp_all [Nat.mul_add] <;> omega

theorem t_le (xs : List V) (h : ∀ x, x ∈ xs → f x≤g x) : total xs f≤total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [tc]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun y e => h y (by simp [e])))

theorem t_eq (xs : List V) (h : ∀ x, x ∈ xs → f x=g x) : total xs f=total xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem rearrange (h : xs.Perm ys) (f : V → Nat) : total xs f=total ys f := by
  induction h <;> simp_all <;> omega

theorem t_cross (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x))=total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [t_const]
  | cons x xs ih => simp only [tc,ih,t_plus]

variable [Covered V] {P Q R : SetOf V}
def mass (P : SetOf V) (f : V → Nat) := total (elems P) f
def all (V : Type) : SetOf V := fun _ => True

theorem mass_le (h : ∀ x, P x → f x≤g x) : mass P f≤mass P g :=
  t_le _ (fun x e => h x (inside.mp e))

theorem mass_same (h : ∀ x, P x → f x=g x) : mass P f=mass P g :=
  t_eq _ (fun x e => h x (inside.mp e))

theorem mass_add (P : SetOf V) (f g : V → Nat) :
    mass P (fun x => f x+g x)=mass P f+mass P g := t_plus _ _ _

theorem mass_times (P : SetOf V) (n : Nat) (f : V → Nat) :
    mass P (fun x => n*f x)=n*mass P f := t_mul _ _ _

theorem mass_const (P : SetOf V) (n : Nat) :
    mass P (fun _ => n)=n*size P := t_const _ _

theorem disjoint_total (h : ∀ x, P x → ¬Q x) (s : ∀ x, R x ↔ P x ∨ Q x)
    (f : V → Nat) : mass R f=mass P f+mass Q f := by
  have a : (elems P ++ elems Q).Nodup := by
    refine List.nodup_append.mpr ⟨clean _,clean _,?_⟩
    rintro x e y l rfl
    exact h x (inside.mp e) (inside.mp l)
  have eq := (List.perm_ext_iff_of_nodup (clean R) a).mpr (by simp [s])
  unfold mass
  rw [rearrange eq f]
  simp [total]

theorem mass_split (s : sub P Q) (f : V → Nat) :
    mass Q f=mass P f+mass (fun x => Q x ∧ ¬P x) f := by
  apply disjoint_total (fun x h t => t.2 h)
  intro x
  by_cases h : P x
  · simp [h,s x h]
  · simp [h]

theorem smaller (s : sub P Q) (f : V → Nat) : mass P f≤mass Q f := by
  have := mass_split s f; omega

theorem zero_mass (f : V → Nat) (h : ∀ x, P x → f x=0) : mass P f=0 := by
  rw [mass_same (g:=fun _ => 0) h,mass_const,Nat.zero_mul]

theorem restrict (P Q : SetOf V) (f : V → Nat) :
    mass P (fun x => if Q x then f x else 0)=mass (fun x => P x ∧ Q x) f := by
  rw [mass_split (P:=fun x => P x ∧ Q x) (Q:=P) (fun _ e => e.1)]
  rw [zero_mass (P:=fun x => P x ∧ ¬(P x ∧ Q x)) _ (by intro x t; exact if_neg (fun z => t.2 ⟨t.1,z⟩)),Nat.add_zero]
  exact mass_same (fun x t => if_pos t.2)

theorem indicator (P Q : SetOf V) :
    mass P (fun x => if Q x then 1 else 0)=size (fun x => P x ∧ Q x) := by
  rw [restrict P Q (fun _ => 1),mass_const,Nat.one_mul]

theorem of_all (P : SetOf V) (f : V → Nat) :
    mass (all V) (fun x => if P x then f x else 0)=mass P f := by
  rw [restrict]; simp [all]

end
end StoneValues.Linear.Wood
