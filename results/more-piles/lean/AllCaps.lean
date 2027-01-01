import Pair
import Bellman
import SmallCaps
import Formula

namespace Caps
set_option maxHeartbeats 1800000

def Stable (k : Nat) : Prop :=
  ∀ x : Board,∀ n : Nat,high x≤n → 2≤n → x.sum≤n+2*k →
    L k ((n+2)::x)%2=L k (n::x)%2

theorem boundary {k : Nat} (hk : 3≤k) : Boundary k := by
  by_cases g : 5≤k
  · exact big_base g
  have h : k=3 ∨ k=4 := by omega
  exact Check.small_base h (Check.all_rows k h)

/-- Uniform sharp result for all move caps at least two. -/
theorem all_caps {k : Nat} (hk : 2≤k) : Period k ∧ Witness k ∧ Stable k := by
  by_cases p : k=2
  · subst k;exact ⟨Pair.pair.1,Pair.pair.2,Pair.stable⟩
  have q := boundary (show 3≤k by omega)
  refine ⟨from_boundary (by omega) q,?_,longer_winner (by omega) q⟩
  by_cases g : 5≤k
  · exact sharp g
  have h : k=3 ∨ k=4 := by omega
  exact Check.small_sharp h (Check.all_rows k h)

theorem free_pile {k : Nat} (hk : 3≤k) (x : Board) (p q : Nat)
    (h : x.sum≤2*k) (l : 3≤q) :
    L k (p::(q+2)::x)=L k (p::q::x)+2 := by
  by_cases g : 5≤k
  · have b : (p::x).sum≤high (p::x)+2*k := by rw [List.sum_cons,high];omega
    rw [perm k (.swap (q+2) p x),perm k (.swap q p x)]
    exact local_period (by omega : 2≤k) _ (by omega) (edge_zone g _ _ b) (edge_zone g _ _ b) (by omega)
  have z : k=3 ∨ k=4 := by omega
  exact Check.two_free (by omega) (Check.base_shift z (Check.all_rows k z)) x p q h l

theorem ones_trim (x : Board) (h : high x≤1) : trim x=List.replicate x.sum 1 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [high] at h
    have r := ih (by omega)
    rw [List.sum_cons]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [Nat.zero_add];exact r
    · rw [Nat.add_comm,List.replicate_succ];exact congrArg (List.cons 1) r

theorem only_flip {k : Nat} (hk : 2≤k) (x : Board) (n : Nat)
    (h : high x≤n) (m : x.sum≤n+2*k) :
    (L k ((n+2)::x)%2≠L k (n::x)%2) ↔ n=1 ∧ x.sum=2*k+1 := by
  obtain ⟨a,b,c⟩ := all_caps hk
  by_cases p : x.sum+1≤n+2*k
  · have := a x n h p;omega
  by_cases q : 2≤n
  · have := c x n h q m;omega
  by_cases r : n=0
  · have := no_piles (show high x=0 by omega);omega
  have u : n=1 := by omega
  subst n
  have s : x.sum=2*k+1 := by omega
  have t := ones_trim x h
  rw [s] at t
  have f (i : Nat) : L k (i::x)=L k (i::List.replicate (2*k+1) 1) := by
    apply trim_eq
    have v : trim (List.replicate (2*k+1) 1)=List.replicate (2*k+1) 1 := by
      apply List.filter_eq_self.mpr
      intro z e
      have := (List.mem_replicate.mp e).2
      simp [this]
    simp only [trim,List.filter_cons] at t v ⊢
    rw [t,v]
  change (L k (3::x)%2≠L k (1::x)%2) ↔ _
  rw [f 3,f 1,b.1,b.2];omega

theorem repeat_period {k : Nat} (hk : 2≤k) (x : Board) (n t : Nat)
    (h : high x≤n) (m : x.sum+1≤n+2*k) :
    L k ((n+2*t)::x)=L k (n::x)+2*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show n+2*(t+1)=n+2*t+2 by omega,
      (all_caps hk).1 _ (n+2*t) (by omega) (by omega),ih]
    omega

theorem unit_row (m : Nat) : high (List.replicate m 1)≤1 ∧ (List.replicate m 1).sum=m := by
  induction m with
  | zero => exact ⟨by decide,rfl⟩
  | succ i ih => rw [List.replicate_succ,high,List.sum_cons];omega

theorem puzzle {k : Nat} (hk : 2≤k) (t : Nat) :
    L k (1::List.replicate (2*k+1) 1)=4 ∧
    L k ((3+2*t)::List.replicate (2*k+1) 1)=5+2*t := by
  have a := unit_row (2*k+1)
  have b := (all_caps hk).2.1
  rw [repeat_period hk _ 3 t (by omega) (by omega),b.2]
  exact ⟨b.1,rfl⟩

end Caps
