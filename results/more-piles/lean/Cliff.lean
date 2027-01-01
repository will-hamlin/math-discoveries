import Example
namespace Caps
set_option maxHeartbeats 1300000

theorem twos_count (m : Nat) :
    let w := List.replicate m 2
    O w=0 ∧ E w=m ∧ w.sum=2*m := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    let w := List.replicate i 2
    have a : O w=0 ∧ E w=i ∧ w.sum=2*i := ih
    rw [List.replicate_succ]
    change O w=0 ∧ E w+1=i+1 ∧ (2::w).sum=2*(i+1)
    rw [List.sum_cons];omega

theorem twos_length {k : Nat} (hk : 2≤k) (m : Nat) (h : 2*m≤3*k+2) :
    L k (List.replicate m 2)=
      if m≤k then 2*m else if m=k+1 then 4 else 2*m-2 := by
  obtain ⟨o,e,s⟩ := twos_count m
  rw [exactA hk (small_total (by omega)) o,e,s]
  unfold valueA
  split <;> first | omega | split <;> omega

theorem cliff {k : Nat} (hk : 2≤k) :
    L k (List.replicate k 2)=2*k ∧
    L k (List.replicate (k+1) 2)=4 ∧
    L k (List.replicate (k+2) 2)=2*k+2 := by
  rw [twos_length hk _ (by omega),twos_length hk (k+1) (by omega),
      twos_length hk (k+2) (by omega)]
  simp [show ¬k+2≤k by omega];omega

theorem extra_pile :
    L 1000 (List.replicate 1000 2)=2000 ∧
    L 1000 (List.replicate 1001 2)=4 ∧
    L 1000 (List.replicate 1002 2)=2002 := cliff (k:=1000) (by decide)

end Caps
