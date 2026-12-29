import Wood

/-! All ordered rooted shapes through five vertices and the cost of repeated copies. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

def forms : Nat → List Form
  | 0 => [.nil]
  | n+1 =>
    let xs := forms n
    .nil :: (xs.flatMap (fun a => xs.map (Form.branch a))).filter
      (fun u => decide (u.count≤n+1))

theorem forms_all (n : Nat) (x : Form) : x ∈ forms n ↔ x.count≤n := by
  induction n generalizing x with
  | zero => cases x <;> simp [forms,Form.count]
  | succ n ih =>
    cases x with
    | nil => simp [forms,Form.count]
    | branch y z =>
      simp only [forms,List.mem_cons,List.mem_filter,List.mem_flatMap,List.mem_map,
        Form.branch.injEq,ih,Form.count]
      constructor
      · rintro (e|⟨_,s⟩)
        · cases e
        · exact of_decide_eq_true s
      · intro u
        exact .inr ⟨⟨y,by omega,z,by omega,rfl,rfl⟩,decide_eq_true u⟩

def tax : Nat → Nat
  | 1 => 12
  | 2 => 6
  | 3 => 4
  | 4 => 2
  | 5 => 1
  | _ => 0

def extra (x : Form) := tax (x.count+1)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem fees : (forms 4).Nodup ∧ (forms 4).length=23 ∧ total (forms 4) extra=50 := by
  decide +kernel

theorem first_fees : ∀ s : Fin 6, 0<s.val → ∀ m : Fin 9,
    (1+m.val)^6≤2^(tax s.val+s.val*m.val) := by
  decide +kernel

theorem next_factor (m : Nat) (g : 8≤m) : (1+(m+1))^6≤2*(1+m)^6 := by
  have a := Nat.pow_le_pow_left (show 9*(1+(m+1))≤10*(1+m) by omega) 6
  rw [Nat.mul_pow,Nat.mul_pow] at a
  have b := Nat.mul_le_mul_right ((1+m)^6) (show 10^6≤9^6*2 by decide)
  rw [Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b) (by decide)

theorem copies (z : Form) (e : z ∈ forms 4) (m : Nat) :
    (1+m)^6≤2^(extra z+(z.count+1)*m) := by
  have f := (forms_all _ _).mp e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m<9
    · exact first_fees ⟨z.count+1,by omega⟩ (by simp) ⟨m,h⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    have a := ih t (by omega)
    apply Nat.le_trans (next_factor t (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left 2 a)
    rw [Nat.mul_comm 2,←Nat.pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_succ]
    omega

end
end StoneValues.Linear.Wood
