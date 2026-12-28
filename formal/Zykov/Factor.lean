import Zykov.Transport
import Zykov.Rounding

/-! An integral factor theorem for capacities supported on a split graph
whose clique has strictly positive capacities. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Factor (C : Mat V) (b : V → ℤ) (A : Mat V) : Prop where
  flip : sym A
  diag : hollow A
  cap : ∀ i j, 0 ≤ A i j ∧ A i j ≤ C i j
  deg : ∀ i, row A i = b i

/-- The directed loads average to a half-integral factor. -/
lemma double_factor {C : Mat V} {b : V → ℤ} (cn : nonnegative C)
    (cs : sym C) (cd : hollow C) (hc : cuts C b b) : ∃ A, DoubleFactor C b A := by
  obtain ⟨A,cap,r,s⟩ := transport cn rfl hc
  refine ⟨fun i j => A i j + A j i, fun i j => add_comm _ _, ?_, ?_, ?_⟩
  · intro i
    have := cap i i
    rw [cd] at this
    dsimp
    omega
  · intro i j
    have := cap i j
    have h := cap j i
    rw [cs j i] at h
    omega
  · intro i
    unfold row at *
    rw [sum_add_distrib,r,s]
    ring

/-- Equal row and column demands on the double cover, plus even total
demand, suffice for an undirected integer factor in this host. -/
theorem integral_factor {C : Mat V} {b : V → ℤ} {Y : V → Prop}
    (cn : nonnegative C) (cs : sym C) (cd : hollow C) (cov : Cover C Y)
    (hc : cuts C b b) (par : (∑ i, b i) % 2 = 0) :
    ∃ A, Factor C b A := by
  obtain ⟨A,ha,hmin⟩ := minimizing (DoubleFactor C b) (fun A => total (oddM A))
    (fun _ h => (odd_mask h.flip h.diag).total_nonneg) (double_factor cn cs cd hc)
  have h : Best C b A := ⟨ha,hmin⟩
  have ho := h.integral cov cs par
  refine ⟨half A, fun i j => by simp [half,h.flip i j],fun i => by simp [half,h.diag i],?_,?_⟩
  · intro i j
    have := h.cap i j
    unfold half
    omega
  · intro i
    have := h.deg i
    have := row_half ho i
    omega

end Zykov
