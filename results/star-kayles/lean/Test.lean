import Lift

/-! A test of the mex rule using one bit for each legal option value. -/
namespace StarKayles

def marks (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => marks f k ||| (1 <<< f k)

theorem member (f : Nat → Nat) (k z : Nat) :
    (marks f k).testBit z = true ↔ ∃ i, i<k ∧ f i=z := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,ih]
    rw [Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨_,by omega,e⟩
      · exact ⟨_,by omega,e⟩
    · rintro ⟨i,h,e⟩
      by_cases u : i=k
      · exact .inr (u ▸ e)
      · exact .inl ⟨i,by omega,e⟩

def splits (g : Row) (s n d : Nat) :=
  marks (fun i => g s i ^^^ g 0 (n-d-i)) (n+1-d)

def options (g : Row) (s n : Nat) :=
  marks (fun r => g r n) s |||
  marks (fun r => g r 0 ^^^ g 0 (n-1)) (s+1) |||
  splits g s n 1 ||| splits g s n 2

theorem present {n : Nat} (hn : 0<n) (g : Row) (s z : Nat) :
    (options g s n).testBit z = true ↔ accepts g s n z := by
  simp only [options,splits,Nat.testBit_or,Bool.or_eq_true,member]
  constructor
  · rintro (((v|⟨r,h,e⟩)|⟨i,h,e⟩)|⟨i,h,e⟩)
    · exact .inl v
    · exact .inr (.inl ⟨r,n-1,by omega,by omega,e⟩)
    · exact .inr (.inr ⟨i,n-1-i,1,.inl rfl,by omega,e⟩)
    · exact .inr (.inr ⟨i,n-2-i,2,.inr rfl,by omega,e⟩)
  · rintro (v|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩)
    · exact .inl (.inl (.inl v))
    · exact .inl (.inl (.inr ⟨r,by omega,by rw [show n-1=j by omega,e]⟩))
    · rcases h with rfl|rfl
      · exact .inl (.inr ⟨i,by omega,by rw [show n-1-i=j by omega,e]⟩)
      · exact .inr ⟨i,by omega,by rw [show n-2-i=j by omega,e]⟩

def pass (g : Row) (s n : Nat) : Bool :=
  let w := g s n
  (options g s n &&& ((1 <<< (w+1))-1)) == ((1 <<< w)-1)

theorem passed {g : Row} {s n : Nat} (hn : 0<n) (h : pass g s n = true) :
    Mex (accepts g s n) (g s n) := by
  unfold pass at h
  simp only [beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul] at h
  have test (z : Nat) (hz : z≤g s n) :
      accepts g s n z ↔ z<g s n := by
    have v := congrArg (fun r : Nat => r.testBit z) h
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show z<g s n+1 by omega),Bool.and_true] at v
    rw [←present hn g s z,v,decide_eq_true_eq]
  exact ⟨fun u => (Nat.lt_irrefl _) ((test _ (Nat.le_refl _)).mp u),
    fun z h => (test z (Nat.le_of_lt h)).mpr h⟩

def run (g : Row) (s lo : Nat) : Nat → Bool
  | 0 => true
  | i+1 => run g s lo i && pass g s (lo+i)

theorem run_ok {g : Row} {s lo count : Nat} (h : run g s lo count = true) :
    ∀ n, lo≤n → n<lo+count → pass g s n = true := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [run,Bool.and_eq_true] at h
    intro n hl hu
    by_cases e : n=lo+count
    · exact e.symm ▸ h.2
    · exact ih h.1 n hl (by omega)

end StarKayles
