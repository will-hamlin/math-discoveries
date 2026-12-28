import Zykov.Optimal

/-!
Rounding a half-integral factor when a clique meets every edge.
The only use of the clique is to join two odd circuits.
-/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C A D E F : Mat V} {b : V → ℤ}

/-- Extract a circuit. In a minimum solution its length must be odd. -/
lemma Best.odd_circuit (h : Best C b A) (hf : Mask F)
    (le : ∀ i j, F i j ≤ oddM A i j) (par : ∀ i, row F i % 2 = 0)
    {s t : V} (ht : F s t = 1) :
    ∃ D, Fits F D ∧ row (used D) s = 2 ∧ ∀ i, row D i = 2 * unitAt s i := by
  obtain ⟨D,q,d,hd,hq,eq⟩ := circuit hf par ht
  rcases hq with rfl|rfl
  · have fit : Fits (oddM A) D := by
      refine ⟨d.flip,fun i j => ?_⟩
      have := d.bound i j
      have := le i j
      omega
    exact (h.no_zero fit (s := s) (by omega) (fun i => by simp [eq])).elim
  · exact ⟨D,d,hd,eq⟩

omit [Fintype V] [DecidableEq V] in
lemma rem_le (h : Mask F) (d : Fits F D) (i j : V) :
    minus F (used D) i j ≤ F i j :=
  sub_le_self _ ((mask_used h d).nonneg i j)

/-- A common basepoint of two edge-disjoint circuits would cancel both
imbalances, so the odd support has maximum degree two. -/
lemma Best.degree_bound (h : Best C b A) (s : V) : row (oddM A) s ≤ 2 := by
  by_contra hc
  obtain ⟨t,ht⟩ := has_one h.mask (i := s) (by omega)
  obtain ⟨D,d,hd,eq⟩ := h.odd_circuit h.mask (fun _ _ => le_rfl) h.par ht
  have hd' := d.delete h.mask
  have hp := rem_par h.mask d h.par (fun i => by rw [eq]; omega)
  obtain ⟨v,hv⟩ := has_one hd' (i := s) (by rw [row_minus,hd]; omega)
  obtain ⟨E,e,_,eq'⟩ := h.odd_circuit hd' (rem_le h.mask d) hp hv
  have z : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  apply h.no_zero (pair_changes h.mask d e z).1
    (pair_pos h.mask d e z (s := s) (by omega))
  intro i
  have h1 := eq i
  have h2 := eq' i
  simp only [row] at *
  rw [sum_add_distrib, ← Finset.mul_sum,h1,h2]
  ring

/-- With even total demand, a single odd circuit cannot exhaust the support. -/
lemma Best.leftover (h : Best C b A) (par : (∑ i, b i) % 2 = 0)
    (d : Fits (oddM A) D) {s : V} (eq : ∀ i, row D i = 2 * unitAt s i) :
    ∃ i j, minus (oddM A) (used D) i j = 1 := by
  by_contra hc
  let B : Mat V := fun i j => A i j + D i j
  have hs : sym B := fun i j => by simp [B,h.flip i j,d.flip i j]
  have hd : hollow B := by
    intro i
    have := d.bound i i
    rw [h.mask.diag] at this
    simp [B,h.diag i,show D i i = 0 by omega]
  have ho : ∀ i j, oddM B i j = 0 := by
    intro i j
    have hi : minus (oddM A) (used D) i j ≠ 1 := fun e => hc ⟨i,j,e⟩
    have bd := d.bound i j
    unfold minus used oddM at hi
    unfold oddM at bd
    unfold oddM B
    split at hi <;> omega
  have ht : total B = 2*(∑ i, b i) + 2 := by
    have e : ∀ i, row B i = 2*b i + 2*unitAt s i := by
      intro i
      rw [← h.deg, ← eq]
      simp [B,row,sum_add_distrib]
    simp [total,e,sum_add_distrib,← Finset.mul_sum]
  have := four_dvd hs hd ho
  omega

/-- The end of a second circuit cannot meet an edge of the first. -/
lemma Best.free_edge (h : Best C b A) (d : Fits (oddM A) D)
    {s w v : V} (hs : row (used D) s = 2) (hw : minus (oddM A) (used D) w v = 1)
    (hp : ∀ i, row (minus (oddM A) (used D)) i % 2 = 0) :
    s ≠ w ∧ oddM A s w = 0 := by
  have m := d.delete h.mask
  have u := mask_used h.mask d
  have a := m.entry_le w v
  have e := hp w
  have f := h.degree_bound w
  have g := h.degree_bound s
  have p := m.entry_le s w
  have q := u.entry_le w s
  rw [u.flip w s] at q
  rw [row_minus] at a e p
  have := u.nonneg s w
  have := m.nonneg s w
  constructor
  · intro he
    subst w
    omega
  · unfold minus at *
    omega

omit [Fintype V] in
private lemma connector {s w : V} (ne : s ≠ w) :
    Mask (edge s w) ∧ ∀ i j, edge s w i j = 1 → (i = s ∧ j = w) ∨ (i = w ∧ j = s) := by
  have h : Mask (fun (i j : V) => if i = j then 0 else 1) := by
    exact ⟨fun i j => by simp [eq_comm],fun i => by simp,fun i j => by split <;> omega⟩
  refine ⟨(single_edge h (i := s) (j := w) (by simp [ne])).1,?_⟩
  intro i j he
  unfold edge arc unitAt at he
  split_ifs at he <;> grind

lemma Best.join (h : Best C b A) (d : Fits (oddM A) D)
    (e : Fits (minus (oddM A) (used D)) E) {s w : V} (hs : row (used D) s = 2)
    (eq : ∀ i, row D i = 2 * unitAt s i) (eq' : ∀ i, row E i = 2 * unitAt w i)
    (ne : s ≠ w) (free : oddM A s w = 0) (pos : 0 < C s w) (cs : sym C) : False := by
  have z : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hfit := (pair_changes h.mask d e z).1
  have hp := pair_pos h.mask d e z (s := s) (by omega)
  obtain ⟨k,hk⟩ := connector ne
  let sign : ℤ := if A s w = 0 then -1 else 1
  have sign_ok : sign = 1 ∨ sign = -1 := by unfold sign; split <;> simp
  apply h.no_change hfit hp k sign_ok
  · intro i j he
    have ok : oddM A s w = 0 ∧ 0 ≤ A s w - 2*sign ∧ A s w - 2*sign ≤ 2*C s w := by
      have := h.cap s w
      unfold oddM at *
      unfold sign
      split <;> omega
    rcases hk i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ok
    · rwa [h.mask.flip,h.flip j i,cs j i] at ok
  · intro i
    rw [row_edge]
    have h1 := eq i
    have h2 := eq' i
    simp only [row] at h1 h2 ⊢
    rw [sum_add_distrib, ← Finset.mul_sum,h1,h2]
    ring

/-- A clique meeting every allowed edge. -/
structure Cover (C : Mat V) (Y : V → Prop) : Prop where
  hit : ∀ i j, 0 < C i j → Y i ∨ Y j
  link : ∀ i j, Y i → Y j → i ≠ j → 0 < C i j

omit [DecidableEq V] in
lemma Best.pivot (h : Best C b A) {Y : V → Prop} (cov : Cover C Y)
    (hf : Mask F) (le : ∀ i j, F i j ≤ oddM A i j) (ex : ∃ u v, F u v = 1) :
    ∃ s t, Y s ∧ F s t = 1 := by
  obtain ⟨u,v,hu⟩ := ex
  have pos : 0 < C u v := by
    have := h.cap u v
    have h₁ := le u v
    unfold oddM at h₁
    omega
  rcases cov.hit u v pos with a|a
  · exact ⟨u,v,a,hu⟩
  · exact ⟨v,u,a,(hf.flip _ _).trans hu⟩

lemma Best.integral (h : Best C b A) {Y : V → Prop} (cov : Cover C Y) (cs : sym C)
    (par : (∑ i, b i) % 2 = 0) : ∀ i j, oddM A i j = 0 := by
  intro i j
  by_contra hc
  have hx := h.mask.bit i j
  obtain ⟨s,t,ys,ht⟩ := h.pivot cov h.mask (fun _ _ => le_rfl) ⟨i,j,by omega⟩
  obtain ⟨D,d,hd,eq⟩ := h.odd_circuit h.mask (fun _ _ => le_rfl) h.par ht
  have rem := d.delete h.mask
  have le := rem_le h.mask d
  have hp := rem_par h.mask d h.par (fun k => by rw [eq]; omega)
  obtain ⟨w,v,yw,hw⟩ := h.pivot cov rem le (h.leftover par d eq)
  obtain ⟨E,e,_,eq'⟩ := h.odd_circuit rem le hp hw
  obtain ⟨ne,free⟩ := h.free_edge d hd hw hp
  exact h.join d e hd eq eq' ne free (cov.link _ _ ys yw ne) cs

end Zykov
