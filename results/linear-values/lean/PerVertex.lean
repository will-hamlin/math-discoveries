import GroupsOf

/-! An upper bound on opening scores in terms of the vertices below each marked node. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} [Covered V]

theorem cap_append (a b : List (SetOf V)) : cap (a++b)=cap a*cap b := by
  induction a <;> simp_all [cap,Nat.mul_assoc]

theorem singles (l : List V) : cap (l.map single)=2^l.length := by
  induction l with
  | nil => simp [cap]
  | cons x l ih =>
    rw [List.map_cons,cap,ih,show size (single x)=1 from unit x,List.length_cons,Nat.pow_succ,Nat.mul_comm]

namespace Roots
variable (F : Roots V) (A : SetOf V) (v : V) (D : Policy)

def small_set (xs : List Form) (x : V) := F.tiny A v D x ∧ F.shape x ∈ xs

theorem group_sum (z : Form) :
    mass (F.group A v D z) (F.charge A D)=(z.count+1)*size (F.group A v D z) := by
  rw [←mass_const]
  apply mass_same
  rintro x ⟨a,b⟩
  simp only [charge,wt,if_neg a.2.1,b,Nat.zero_add,Nat.add_comm]

theorem form_bound (xs : List Form) (d : xs.Nodup) (s : xs ⊆ D.names) :
    cap (xs.map (F.group A v D))^D.mult ≤ 2^(total xs D.fee+mass (F.small_set A v D xs) (F.charge A D)) := by
  induction xs with
  | nil => simp [cap]; exact Nat.pow_pos (by decide)
  | cons z xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have t := ih b (fun _ e => s (List.mem_cons_of_mem _ e))
    have f := D.rule z (s (List.mem_cons.mpr (.inl rfl))) (size (F.group A v D z))
    have w : mass (F.small_set A v D (z::xs)) (F.charge A D)=mass (F.group A v D z) (F.charge A D)+
        mass (F.small_set A v D xs) (F.charge A D) := by
      apply disjoint_total
      · rintro x ⟨_,e⟩ ⟨_,h⟩; exact a (e ▸ h)
      · intro x; simp only [small_set,group,List.mem_cons,and_or_left]
    rw [w,F.group_sum,List.map_cons,cap,Nat.mul_pow,tc]
    apply Nat.le_trans (Nat.mul_le_mul f t)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem short_bill : cap (D.names.map (F.group A v D))^D.mult≤2^(total D.names D.fee+mass (F.tiny A v D) (F.charge A D)) := by
  have t := F.form_bound A v D D.names D.clean (fun _ e => e)
  have eq : F.small_set A v D D.names=F.tiny A v D := by
    funext x
    exact propext ⟨And.left,fun e => ⟨e,D.complete _ e.2.2⟩⟩
  rwa [eq] at t

theorem long_bill : cap ((elems (F.heavy A v D)).map single)^D.mult≤
    2^(mass (F.heavy A v D) (F.charge A D)) := by
  rw [singles,←Nat.pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) (F.big_bill A v D)

theorem rate_for : (F.edges.score (single v)+1)^D.mult≤2^(D.mult+total D.names D.fee+D.mult*F.along A v+F.bill A v) := by
  have money : D.mult*F.along A v+F.bill A v =
      mass (F.tiny A v D) (F.charge A D)+mass (F.heavy A v D) (F.charge A D) := by
    rw [←F.accounted A v D]
    exact mass_split (P:=F.tiny A v D) (fun x t => t.1) _
  apply Nat.le_trans (Nat.pow_le_pow_left (F.classes A v D).bound D.mult)
  rw [groups,cap,cap_append,Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (F.up_cap v) D.mult)
    (Nat.mul_le_mul (F.long_bill A v D) (F.short_bill A v D)))
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rate : (F.edges.score (single v)+1)^6≤2^(56+6*F.along A v+F.bill A v) := by
  have h := F.rate_for A v six
  change _≤2^(6+total (forms 4) extra+6*F.along A v+F.bill A v) at h
  rw [fees.2.2] at h
  exact h

end Roots

end
end StoneValues.Linear.Wood
