import Desk

/-! The empty mask means take the coin. Every nonempty mask takes exactly those cards. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section

open Dot
variable {m t j : Nat}

def read (m a : Nat) : SetOf (Dot m)
  | .start => True
  | .plain => a.testBit 0=true
  | .card i => a.testBit (i.val+1)=true
  | .bonus _ => False

def coins (a : Nat) := if a=0 then 0 else 1

theorem encode (n : Nat) (f : Nat → Prop) :
    ∃ a, a<2^n ∧ ∀ i, i<n → (a.testBit i=true ↔ f i) := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,fun i b => (Nat.not_lt_zero _ b).elim⟩
  | succ n ih =>
    obtain ⟨a,l,t⟩ := ih (fun i => f (i+1))
    let b := if f 0 then 1 else 0
    have h : b≤1 := by unfold b; split <;> omega
    refine ⟨2*a+b,by rw [Nat.pow_succ]; omega,?_⟩
    rintro (_|i) v
    · rw [Nat.testBit_zero,decide_eq_true_eq]
      by_cases w : f 0 <;> simp [b,w] <;> omega
    · rw [Nat.testBit_succ,show (2*a+b)/2=a by omega]
      exact t i (by omega)

theorem unique_mask {a b : Nat} (la : a<2^(m+1)) (lb : b<2^(m+1))
    (e : read m a=read m b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<m+1
  · cases i with
    | zero => exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun e .plain))
    | succ i => exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun e (.card ⟨i,by omega⟩)))
  · have w : 2^(m+1)≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le la w),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lb w)]

theorem idle (m : Nat) : read m 0=initial m := by
  funext x
  cases x <;> simp [read,initial,single]

theorem legal (a : Fin (2^(m+1))) :
    Turn (deck m t j) (initial m) 1 (read m a.val) (coins a.val) := by
  by_cases u : a.val=0
  · exact .inr ⟨by rw [u,idle],by simp [coins,u]⟩
  refine .inl ⟨⟨?_,?_,?_⟩,by simp [coins,u]⟩
  · rintro x (e : x=.start); subst x; trivial
  · intro h
    rw [←idle] at h
    exact u (unique_mask a.isLt (Nat.two_pow_pos _) h.symm)
  · rintro (_|_|i|i) b v
    · exact (v rfl).elim
    · exact (ready _ _ _ _).mpr (.inl rfl)
    · exact (ready _ _ _ _).mpr (.inr ⟨i,rfl⟩)
    · exact b.elim

theorem all (q : SetOf (Dot m)) (n : Nat) (a : Turn (deck m t j) (initial m) 1 q n) :
    ∃ b : Fin (2^(m+1)), q=read m b.val ∧ n=coins b.val := by
  rcases a with ⟨s,rfl⟩|⟨rfl,d⟩
  · let f : Nat → Prop := fun i =>
      if i=0 then q .plain else ∃ w : Fin m, w.val+1=i ∧ q (.card w)
    obtain ⟨b,h,t⟩ := encode (m+1) f
    have eq : q=read m b := by
      funext x; apply propext; cases x with
      | start => exact iff_true_intro (s.1 _ rfl)
      | plain => simpa [f,read] using (t 0 (by omega)).symm
      | card w =>
        change q (.card w) ↔ b.testBit (w.val+1)=true
        rw [t _ (by omega)]
        simp [f,←Fin.ext_iff]
      | bonus i => exact iff_false_intro (untouched s ((hidden _ _ _ _).mpr ⟨_,rfl⟩))
    have ne : b≠0 := fun y => s.2.1 ((eq.trans (by rw [y,idle])).symm)
    exact ⟨⟨b,h⟩,eq,by simp [coins,ne]⟩
  · exact ⟨⟨0,Nat.two_pow_pos _⟩,(idle m).symm,show n=0 by omega⟩

theorem bijection (m t j : Nat) :
    (∀ a : Fin (2^(m+1)), Turn (deck m t j) (initial m) 1 (read m a.val) (coins a.val)) ∧
    (∀ q n, Turn (deck m t j) (initial m) 1 q n →
      ∃ b : Fin (2^(m+1)), q=read m b.val ∧ n=coins b.val) ∧
    (∀ a b : Fin (2^(m+1)), read m a.val=read m b.val → a=b) :=
  ⟨legal,all,fun a b h => Fin.ext (unique_mask a.isLt b.isLt h)⟩

theorem openings : 2^(9+1)=1024 := by decide

end
end StoneValues.HiddenGame.Desk
