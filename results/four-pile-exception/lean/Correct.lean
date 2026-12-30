import Deltas

/-! A checked fixed point uniquely determines one whole value class. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

variable {c d i j u t r s : Nat}

def Remains (r n : Nat) := Clean r ∧ ∀ a b c d, Board a b c d →
  (r.testBit (index a b c d)=true ↔ n≤g [a,b,c,d])

def Correct (s n : Nat) := Clean s ∧ ∀ a b c d, Board a b c d →
  (s.testBit (index a b c d)=true ↔ g [a,b,c,d]=n)

theorem start : Remains grid 0 := by
  constructor
  · exact fun _ _ _ _ v => (grid_bit v).mp
  · intro a b c d h
    unfold Board at h
    unfold index
    rw [grid_bit (by unfold InBox; omega)]
    unfold Active
    omega

theorem fixed_bit (e : s=r ^^^ rest r s) (j : Nat) :
    s.testBit j=true ↔ r.testBit j=true ∧ ¬(shifted s).testBit j=true := by
  have f := congrArg (fun v : Nat => v.testBit j) e
  simp only [Nat.testBit_xor, rest, Nat.testBit_and] at f
  rw [f]
  cases r.testBit j <;> cases (shifted s).testBit j <;> decide

theorem first (v : Remains r n) (e : s=r ^^^ rest r s) : Correct s n := by
  have l : Clean s := by
    intro a b c d h f
    exact v.1 _ _ _ _ h ((fixed_bit e _).mp f).1
  refine ⟨l,?_⟩
  intro a b c d h
  induction q : [a,b,c,d].sum using Nat.strongRecOn generalizing a b c d with
  | ind z ih =>
    have equiv : (shifted s).testBit (index a b c d)=true ↔ offers [a,b,c,d] n := by
      rw [shifted_iff l h]
      constructor
      · rintro ⟨i,j,u,t,p,w,g₁⟩
        have f := down p
        exact ⟨_,p,(ih [i,j,u,t].sum (by omega) i j u t w rfl).mp g₁⟩
      · rintro ⟨y,p,f⟩
        obtain ⟨i,j,u,t,_,_,_,_,_,rfl⟩ := get_delta p
        have w : Board (a-i) (b-j) (c-u) (d-t) := by unfold Board at *; omega
        have b₁ := down p
        exact ⟨_,_,_,_,p,w,(ih _ (by rw [← q]; exact b₁) _ _ _ _ w rfl).mpr f⟩
    rw [fixed_bit e,v.2 _ _ _ _ h,equiv]
    constructor
    · rintro ⟨a₁,a₂⟩
      apply Nat.le_antisymm _ a₁
      exact Nat.le_of_not_gt (fun l₁ => a₂ (opt l₁))
    · intro a₁
      exact ⟨by omega,by rw [← a₁]; exact (rule _).1.1⟩

theorem after (v : Remains r n) (h : Correct s n) : Remains (r ^^^ s) (n+1) := by
  constructor
  · intro a b c d f p
    rw [Nat.testBit_xor] at p
    cases a₁ : r.testBit (addr a b c d) with
    | true => exact v.1 _ _ _ _ f a₁
    | false =>
      simp [a₁] at p
      exact h.1 _ _ _ _ f p
  · intro a b c d f
    rw [Nat.testBit_xor]
    have l := v.2 _ _ _ _ f
    have u := h.2 _ _ _ _ f
    cases g₁ : r.testBit (index a b c d) <;> cases g₂ : s.testBit (index a b c d) <;>
      simp [g₁,g₂] at l u ⊢ <;> omega

theorem answer {ss : List Nat} (v : Remains r n) (e : check r ss=true)
    (h : Board a b c d) (k : query ss (index a b c d)<16) :
    g [a,b,c,d]=n+query ss (index a b c d) := by
  induction ss generalizing r n with
  | nil => simp [query] at k
  | cons f fs ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq] at e
    have p := first v e.1
    rw [query] at k ⊢
    split
    next u => simpa using (p.2 _ _ _ _ h).mp u
    next u =>
      rw [if_neg u] at k
      have d := ih (after v p) e.2 (by omega)
      omega

end
end PileCodes
