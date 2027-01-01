import Goal

/-! Smith remoteness as a bounded recursion. The winner plays as quickly
as possible, the loser as slowly as possible. -/
namespace Seven.Clock
set_option maxHeartbeats 900000

structure Rule (opt : Nat → Prop) (r : Nat) : Prop where
  next : 0 < r → ∃ j, opt j ∧ r = j+1
  delay : r%2=0 → ∀ j, opt j → j%2=1 ∧ j<r
  hurry : r%2=1 → ∀ j, opt j → j%2=0 → r≤j+1

theorem least (p : Nat → Prop) (v : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,h⟩ := v
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, p j ∧ j<i
    · obtain ⟨j,a,b⟩ := e
      exact ih _ b a
    exact ⟨i,h,fun j q => Nat.le_of_not_gt fun u => e ⟨j,q,u⟩⟩

theorem pick_exists (bound : Nat) (opt : Nat → Prop) (small : ∀ j, opt j → j < bound) :
    ∃ r, r ≤ bound ∧ Rule opt r := by
  by_cases h : ∃ i, opt i ∧ i%2=0
  · obtain ⟨i,⟨a,b⟩,q⟩ := least _ h
    exact ⟨i+1,small i a,fun _ => ⟨i,a,rfl⟩,by omega,
      fun _ j l k => Nat.succ_le_succ (q j ⟨l,k⟩)⟩
  have odd : ∀ i, opt i → i%2=1 := by
    intro i a
    by_cases e : i%2=0
    · exact False.elim (h ⟨i,a,e⟩)
    omega
  by_cases any : ∃ i, opt i
  · obtain ⟨w,z⟩ := any
    obtain ⟨_,⟨i,a,rfl⟩,q⟩ := least (fun n => ∃ j, opt j ∧ n=bound-j)
      ⟨_,w,z,rfl⟩
    refine ⟨i+1,small i a,fun _ => ⟨i,a,rfl⟩,?_,?_⟩
    · intro _ j t
      have := q _ ⟨j,t,rfl⟩
      have si := small i a
      exact ⟨odd j t,by omega⟩
    · have := odd i a; omega
  exact ⟨0,Nat.zero_le _,by omega,fun _ j t => False.elim (any ⟨j,t⟩),by omega⟩

variable {α : Type} (m : α → α → Prop) (height : α → Nat)
  (down : ∀ x y, m x y → height y < height x)

noncomputable def pick (bound : Nat) (opt : Nat → Prop) : Fin (bound+1) :=
  let ex := pick_exists bound (fun j => opt j ∧ j<bound) (fun _ h => h.2)
  ⟨ex.choose,Nat.lt_succ_of_le ex.choose_spec.1⟩

noncomputable def game (down : ∀ x y, m x y → height y < height x) (x : α) : Fin (height x+1) :=
  pick (height x) fun n => ∃ y, ∃ _h : m x y, (game down y).val=n
termination_by height x
decreasing_by exact down _ _ _h

noncomputable def value (x : α) := (game m height down x).val

theorem rule (x : α) :
    Rule (fun j => ∃ y, m x y ∧ value m height down y=j) (value m height down x) := by
  let q := fun j => ∃ y, m x y ∧ value m height down y=j
  have h : (fun j => q j ∧ j < height x) = q := by
    funext j
    apply propext
    refine ⟨And.left, fun u => ⟨u,?_⟩⟩
    obtain ⟨y,l,rfl⟩ := u
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (game m height down y).isLt) (down _ _ l)
  have t := (pick_exists (height x) (fun j => q j ∧ j<height x) (fun _ h => h.2)).choose_spec.2
  change Rule (fun j => q j ∧ j<height x) (pick (height x) q).val at t
  rw [h] at t
  change Rule q (game m height down x).val
  rw [game]
  have eq : (fun n => ∃ y, ∃ _h : m x y, (game m height down y).val=n) = q := by
    funext n
    apply propext
    constructor <;> rintro ⟨y,l,v⟩ <;> exact ⟨y,l,v⟩
  rw [eq]
  exact t

end Seven.Clock
