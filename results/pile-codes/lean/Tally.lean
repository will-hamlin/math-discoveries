import Aim

/-! Counting labeled selections. Each branch of the sum means
leave or take one. A zero pile gives only one branch. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def tally : List Nat → (List Nat → Nat) → Nat
  | [], f => f []
  | 0::x, f => tally x (fun y => f (0::y))
  | (n+1)::x, f => tally x (fun y => f ((n+1)::y)+f (n::y))

variable {f r : List Nat → Nat}

theorem tally_ext (l : ∀ y, Pick x y → f y=r y) : tally x f=tally x r := by
  induction x generalizing f r with
  | nil => exact l _ (.inl rfl)
  | cons n x ih =>
    cases n with
    | zero =>
      rw [tally,tally]
      exact ih (fun y p => l _ (pick_cons.mpr ⟨p,.inl rfl⟩))
    | succ n =>
      rw [tally,tally]
      apply ih
      intro y p
      rw [l _ (pick_cons.mpr ⟨p,.inl rfl⟩),l _ (pick_cons.mpr ⟨p,.inr rfl⟩)]

theorem tally_add (x : List Nat) (f r : List Nat → Nat) :
    tally x (fun y => f y+r y)=tally x f+tally x r := by
  induction x generalizing f r with
  | nil => rfl
  | cons n x ih =>
    cases n with
    | zero => rw [tally,tally,tally,ih (fun y => f (0::y)) (fun y => r (0::y))]
    | succ n =>
      rw [tally,tally,tally,← ih]
      apply tally_ext
      intro y _
      omega

theorem tally_none (x : List Nat) : tally x (fun _ => 0)=0 := by
  induction x with
  | nil => rfl
  | cons n x ih => cases n <;> simpa [tally] using ih

theorem tally_eq (x y : List Nat) :
    tally x (fun z => if z=y then 1 else 0) = if Pick x y then 1 else 0 := by
  induction x generalizing y with
  | nil =>
    have a : Pick [] y ↔ []=y := by
      constructor
      · rintro (rfl|h)
        · rfl
        · cases h
      · exact Or.inl
    simp [tally,a]
  | cons n x ih =>
    cases y with
    | nil =>
      have a : ¬Pick (n::x) [] := by rintro (e|e) <;> cases e
      rw [if_neg a]
      cases n <;> simp [tally,tally_none]
    | cons m y =>
      rw [pick_cons]
      cases n with
      | zero =>
        rw [tally]
        by_cases e : m=0
        · subst m; simpa using ih y
        · simp [Ne.symm e, tally_none]
      | succ n =>
        rw [tally,tally_add (f:=fun z => if (n+1)::z=m::y then 1 else 0)
          (r:=fun z => if n::z=m::y then 1 else 0)]
        by_cases a : n=m
        · subst m; simpa [tally_none] using ih y
        by_cases b : n+1=m
        · subst m; simpa [tally_none] using ih y
        simp [a,b,tally_none]

def ways (x : List Nat) (k : Nat) := tally x (fun y => if g y=k then 1 else 0)

theorem twice (h : x.sum<n) : ways (n::x) v=ways x (v/2) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold ways
    rw [tally]
    apply tally_ext
    intro y p
    have a := within p
    have b := pair y n (by omega)
    split <;> split <;> split <;> omega

theorem blocks (t : Towers k x) (v : Nat) : ways x v=ways (x.drop k) (v/2^k) := by
  induction k generalizing x v with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => cases t
    | cons n x =>
      rw [Towers] at t
      rw [twice t.1,ih t.2,Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul]
      rfl

theorem ways_zero (x : List Nat) : ways x 0=1 := by
  have d : ways x 0=tally x (fun z => if z=aim 0 x then 1 else 0) := by
    apply tally_ext
    intro y p
    have a := aim_iff (k:=0) (x:=x) trivial p
    simp only [Nat.pow_zero,Nat.succ.injEq] at a
    simp [a]
  rw [d,tally_eq,if_pos (aim_pick _ _)]

end
end PileCodes
