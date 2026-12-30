import Labels

/-! Two extra counters change the value from one to six to seven. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

theorem triangle_bound (h : c<a+b) : value a b c≤5 := by
  unfold value table
  split
  · omega
  · repeat' first | omega | split

theorem six (ab : a≤b) (bc : b≤c) :
    label a b c=6 ↔ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧ a+b≤c := by
  rw [sorted ab bc]
  by_cases h : c<a+b
  · have := triangle_bound h
    omega
  unfold value table
  rw [if_pos (show min (a+b-c) 3=0 by omega)]
  split <;> split <;> omega

theorem seven (ab : a≤b) (bc : b≤c) :
    label a b c=7 ↔ a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ a+b<c := by
  rw [sorted ab bc]
  by_cases h : c<a+b
  · have := triangle_bound h
    omega
  unfold value table
  rw [if_pos (show min (a+b-c) 3=0 by omega)]
  split <;> split <;> omega

theorem one (ab : a<b) (oa : a%2=1) (eb : b%2=0) :
    label a b (a+b-1)=1 := by
  rw [sorted (by omega) (by omega)]
  unfold value table
  rw [if_neg (by omega),if_pos (by omega),if_pos (by omega)]

theorem change (ab : a<b) (oa : a%2=1) (eb : b%2=0) :
    label a b (a+b-1)=1 ∧ label a b (a+b)=6 ∧ label a b (a+b+1)=7 :=
  ⟨one ab oa eb,(six (by omega) (by omega)).mpr (by omega),
    (seven (by omega) (by omega)).mpr (by omega)⟩

end ThreePiles
