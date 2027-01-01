import Rows
import Orders

/-!
The same period works for every row in a finite initial segment. We control
both that period and the first column from which it works.
-/
namespace Chomp.Pulse
open Finset Mex
open scoped Classical
noncomputable section
variable {n r q p t N s k : ℕ}

def budget (n : ℕ) := ∏ i ∈ range n, landau (i+1)
def cutoff (n p : ℕ) := 2*n+n^6*p

theorem budget_step (n : ℕ) : budget (n+1) = budget n * landau (n+1) := by
  rw [budget,prod_range_succ,budget]

theorem budget_bound (n : ℕ) : budget n ≤ n ^ (n*Nat.sqrt (2*n)) := by
  by_cases e : n = 0
  · subst n; simp [budget]
  have b := prod_le_pow_card (range n) (fun i => landau (i+1)) (n ^ Nat.sqrt (2*n))
    (fun i hi => landau_bound (by omega) (mem_range.mp hi))
  rwa [card_range,← Nat.pow_mul,Nat.mul_comm (Nat.sqrt (2*n)) n] at b

theorem room (le : p ≤ k) :
    cutoff n p + 1 + (n+1)*(n+1)*(n+1)*((n+1)*(n+1)*p) ≤ cutoff (n+1) k := by
  have aux : n^6 ≤ (n+1)^5*n := by
    rw [pow_succ n 5]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have eq : (n+1)^6 = (n+1)^5*n+(n+1)^5 := by rw [pow_succ _ 5,Nat.mul_add,Nat.mul_one]
  have a := Nat.mul_le_mul_right p aux
  have b := Nat.mul_le_mul_left ((n+1)^6) le
  have e : (n+1)*(n+1)*(n+1)*((n+1)*(n+1)*p) = (n+1)^5*p := by ring
  unfold cutoff
  rw [e,eq]
  rw [eq,Nat.add_mul] at b
  omega

theorem Tail.later (h : Tail n N p) (le : N ≤ s) : Tail n s p :=
  fun r b q u => h r b q (le.trans u)

theorem append_row (tail : Tail n (cutoff n p) p) (pos : 0 < p) :
    ∃ S ≤ (n+1)*(n+1)*(n+1)*((n+1)*(n+1)*p), ∃ σ : Equiv.Perm (Fin (n+1)),
      Tail (n+1) (cutoff n p+1+S) (orderOf σ*p) := by
  let s := cutoff n p + 1
  have b : 2*n+1 ≤ s := by unfold s cutoff; omega
  have early := tail.later (show cutoff n p ≤ s by unfold s;omega)
  have own : ∃ S ≤ (n+1)*(n+1)*(n+1)*((n+1)*(n+1)*p), ∃ σ : Equiv.Perm (Fin (n+1)),
      ∀ q ≥ s+S, offset (q+orderOf σ*p) n = offset q n := by
    by_cases live : Live n
    · obtain ⟨S,le,σ,h⟩ := (row live b pos early).periodic
      refine ⟨S,le,σ,?_⟩
      intro q hq
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_assoc s S u,Nat.add_assoc s (S+u) (orderOf σ*p)]
      exact h u
    obtain ⟨v,_,_,h⟩ := stale live
    refine ⟨0,Nat.zero_le _,1,fun q hq => ?_⟩
    exact (h _ (by omega)).2.trans (h _ (by omega)).2.symm
  obtain ⟨S,le,σ,h⟩ := own
  refine ⟨S,le,σ,?_⟩
  intro r hr q hq
  by_cases eq : r = n
  · subst r;exact h q hq
  exact tail.multiple (by omega) (by omega) _

theorem effective (n : ℕ) : ∃ p, 0 < p ∧ p ≤ budget n ∧ Tail n (cutoff n p) p := by
  induction n with
  | zero => exact ⟨1,by decide,by simp [budget],by intro r hr;omega⟩
  | succ n ih =>
    obtain ⟨p,pos,le,h⟩ := ih
    obtain ⟨S,b,σ,k⟩ := append_row h pos
    have up : p ≤ orderOf σ*p := Nat.le_mul_of_pos_left p (orderOf_pos _)
    refine ⟨orderOf σ*p,lt_of_lt_of_le pos up,?_,k.later ?_⟩
    · rw [budget_step,Nat.mul_comm]
      exact Nat.mul_le_mul le (order_bound σ)
    exact (Nat.add_le_add_left b _).trans (room up)

/-- Any period known to work eventually works throughout an existing periodic tail. -/
theorem exchange (h : Tail n N k) (pos : 0 < k) (endp : Tail n t p) :
    Tail n N p := by
  intro r hr q l
  have a := h.multiple hr (show N ≤ q+p by omega) t
  have b := h.multiple hr l t
  have c := Nat.le_mul_of_pos_right t pos
  have d := endp r hr (q+t*k) (by omega)
  rw [show q+t*k+p=q+p+t*k by omega] at d
  exact a.symm.trans (d.trans b)

/-- The cutoff is polynomial in the number of rows and linear in any
actual common period, even if a supplied period is much smaller than budget. -/
theorem any_period (pos : 0 < p) (endp : Tail n t p) : Tail n (cutoff n p) p := by
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    have h : Tail n t p := fun r hr => endp r (by omega)
    obtain ⟨S,b,σ,k⟩ := append_row (ih h) pos
    have le : cutoff n p+1+S ≤ cutoff (n+1) p :=
      (Nat.add_le_add_left b _).trans (room le_rfl)
    exact (exchange k (Nat.mul_pos (orderOf_pos _) pos) endp).later le

theorem boards (n : ℕ) : ∃ p, 0 < p ∧ p ≤ budget n ∧ p ≤ n^(n*Nat.sqrt (2*n)) ∧
    ∀ r < n, (∃ v ≤ 2*r, ∀ q ≥ 2*r+1, f q r = v) ∨
      (Live r ∧ ∀ q ≥ cutoff n p, f (q+p) r = f q r + p) := by
  obtain ⟨p,pos,le,h⟩ := effective n
  refine ⟨p,pos,le,le.trans (budget_bound _),?_⟩
  intro r hr
  by_cases b : Live r
  · refine .inr ⟨b,fun q l => ?_⟩
    have e := h r hr q l
    unfold cutoff at l
    have := b q (by omega)
    have := b (q+p) (by omega)
    unfold offset at e
    omega
  obtain ⟨v,le,_,a⟩ := stale b
  exact .inl ⟨v,le,fun q l => (a q l).1⟩

end
end Chomp.Pulse
