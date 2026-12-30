import Layers

/-! Change exactly the parities that disagree with the target. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def mark (k : Nat) := if k=1 then 1 else 0

def aim : Nat → List Nat → List Nat
  | _, [] => []
  | k, n::x => (if n%2=mark k then n else n-1)::aim (k-1) x

theorem pattern_cons : Pattern k (n::x) ↔ n%2=mark k ∧ Pattern (k-1) x := by
  cases k with
  | zero => simp [Pattern,mark,odds]
  | succ k => simp [Pattern,mark]

theorem aim_pick (k : Nat) (x : List Nat) : Pick x (aim k x) := by
  induction x generalizing k with
  | nil => exact .inl rfl
  | cons n x ih =>
    rw [aim,pick_cons]
    exact ⟨ih _,by split <;> omega⟩

theorem aim_hit (s : Towers k x) : Pattern k (aim k x) := by
  induction x generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ => cases s
  | cons n x ih =>
    rw [aim,pattern_cons]
    cases k with
    | zero =>
      exact ⟨by simp only [mark, Nat.zero_ne_one, if_false]; split <;> omega,ih (k:=0) trivial⟩
    | succ k =>
      rw [Towers] at s
      exact ⟨by simp only [mark]; split <;> split <;> omega,ih s.2⟩

theorem aim_forced (p : Pick x y) (u : Pattern k y) : y=aim k x := by
  induction x generalizing y k with
  | nil =>
    rcases p with rfl|p
    · rfl
    · cases p
  | cons n x ih =>
    obtain ⟨m,z,rfl,p,b⟩ := pick_cases p
    rw [pattern_cons] at u
    rw [aim, ih p u.2]
    congr 1
    split <;> omega

theorem aim_iff (s : Towers k x) (p : Pick x y) :
    g y+1=2^k ↔ y=aim k x := by
  rw [ones (relax_pick s p)]
  exact ⟨aim_forced p,fun e => e.symm ▸ aim_hit s⟩

end
end PileCodes
