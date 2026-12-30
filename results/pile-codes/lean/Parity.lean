import Piles

/-! Odd and positive pile counts, with a way to choose a prescribed
number of piles of each parity. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def odds : List Nat → Nat
  | [] => 0
  | n::x => n%2+odds x

def live : List Nat → Nat
  | [] => 0
  | n::x => min n 1+live x

theorem counts (x : List Nat) :
    odds x ≤ live x ∧ live x ≤ x.sum ∧ (x.sum=0 ↔ live x=0) ∧ x.sum%2=odds x%2 := by
  induction x with
  | nil => decide
  | cons n x ih => simp only [odds, live, List.sum_cons]; omega

theorem stats (p : Step x y) :
    live y≤live x ∧ x.sum≤y.sum+live x ∧
    odds y+y.sum≤odds x+x.sum ∧ odds x+y.sum≤odds y+x.sum ∧
    (odds x=0 → 0<odds y) := by
  induction p with
  | head => simp only [live,odds,List.sum_cons]; omega
  | tail _ ih => simp only [live,odds,List.sum_cons]; omega
  | both _ ih => simp only [live,odds,List.sum_cons]; omega

theorem select_any (x : List Nat) (a b : Nat) (ha : a≤odds x) (hb : b+odds x≤live x) :
    ∃ y, Pick x y ∧ y.sum+a+b=x.sum ∧ odds y+a=odds x+b := by
  induction x generalizing a b with
  | nil =>
    refine ⟨[],.inl rfl,?_⟩
    simp only [live,odds,List.sum_nil] at *
    omega
  | cons n x ih =>
    simp only [live,odds] at ha hb
    by_cases u : a≤odds x ∧ b+odds x≤live x
    · obtain ⟨y,p,e,f⟩ := ih a b u.1 u.2
      refine ⟨n::y,pick_cons.mpr ⟨p,.inl rfl⟩,?_⟩
      simp only [List.sum_cons,odds]; omega
    have d := counts x
    cases n with
    | zero => omega
    | succ k =>
      by_cases w : k%2=0
      · obtain ⟨y,p,e,f⟩ := ih (a-1) b (by omega) (by omega)
        refine ⟨k::y,pick_cons.mpr ⟨p,.inr rfl⟩,?_⟩
        simp only [List.sum_cons,odds]; omega
      · obtain ⟨y,p,e,f⟩ := ih a (b-1) (by omega) (by omega)
        refine ⟨k::y,pick_cons.mpr ⟨p,.inr rfl⟩,?_⟩
        simp only [List.sum_cons,odds]; omega

theorem select_step (x : List Nat) (a b : Nat) (ha : a≤odds x) (hb : b+odds x≤live x)
    (v : 0<a+b) : ∃ y, Step x y ∧ y.sum+a+b=x.sum ∧ odds y+a=odds x+b := by
  obtain ⟨y,(rfl|p),e,f⟩ := select_any x a b ha hb
  · omega
  · exact ⟨_,p,e,f⟩

theorem zero (x : List Nat) : g x=0 ↔ odds x=0 := by
  induction e : x.sum using Nat.strongRecOn generalizing x with
  | ind h ih =>
    constructor
    · intro r
      by_cases l : odds x=0
      · exact l
      have a := counts x
      obtain ⟨y,p,b,c⟩ := select_step x (odds x) 0 (by omega) (by omega) (by omega)
      have g₁ := (ih y.sum (by omega) y rfl).mpr (by omega)
      exact False.elim (diff p (g₁.trans r.symm))
    · intro l
      apply Nat.eq_zero_of_le_zero
      apply upper; intro y p u
      have b := down p
      have c := stats p
      have d := (ih y.sum (by omega) y rfl).mp u
      omega

end
end PileCodes
