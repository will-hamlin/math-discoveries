import Strict

/-! The corrected period multiplier. Interior choices yield a spare slot.
Without an interior choice the state simply rotates. -/
namespace Mex
open Finset Function
open scoped Classical
noncomputable section
namespace Stream
variable {m p s z t : ℕ} (a : Stream m p)

def column (s : ℕ) (x : Fin m) : Word := fun n => a.bit (s+n*p) x

theorem has_profiles (g : a.good (fun t => s ≤ t)) :
    ∃ b : Profiles m, b.word = a.column s := by
  obtain ⟨σ,hσ⟩ := a.block g s (fun _ => True)
    (fun i _ h _ => show s ≤ s+i*p+h by omega)
  have eq (x : Fin m) (k : ℕ) : a.column s ((σ^k) x) = slide^[k] (a.column s x) := by
    funext i
    rw [slide_apply]
    exact propext (a.powers s (i+k) σ (fun j _ => hσ j trivial) i k le_rfl x).symm
  have cyc (x : Fin m) : a.column s x ∈ periodicPts slide := by
    apply mk_mem_periodicPts (orderOf_pos σ)
    change slide^[orderOf σ] (a.column s x) = a.column s x
    rw [← eq,pow_orderOf_eq_one]
    rfl
  exact ⟨⟨a.column s,fun x k => ⟨_,eq x k⟩,cyc⟩,rfl⟩

theorem nested (g : a.good (fun t => s ≤ t)) (k : ℕ)
    (bit : a.bit (s+k*p) (a.pick s)) : a.bit (s+k*p) 0 := by
  rw [a.zero]
  have p₀ : a.pick s < a.pick (s+k*p) := by
    rcases lt_trichotomy (a.pick s) (a.pick (s+k*p)) with lt | e | gt
    · exact lt
    · rw [e] at bit
      exact False.elim (a.vacant _ bit)
    exact False.elim (g _ (by omega) _ le_rfl (phase_mul _ _ _) gt bit)
  omega

theorem interior (g : a.good (fun t => s ≤ t))
    (pos : 0 < a.pick s) (lt : a.pick s < m) :
    ∃ k, Factor m (a.weight s) k ∧ ∀ i, a.pick (s+i+k*p) = a.pick (s+i) := by
  obtain ⟨b,e⟩ := a.has_profiles g
  let zero : Fin m := ⟨0,a.width_pos⟩
  let x : Fin m := ⟨a.pick s,lt⟩
  have rel : ∀ n, b.word x n → b.word zero n := by
    rw [e];exact a.nested g
  have y : b.word zero 0 := by simpa [e,column,zero] using (a.zero _).mpr pos
  have n : ¬b.word x 0 := by simpa [e,column,x] using a.vacant s
  obtain ⟨T,fit,h⟩ := b.spare zero x rel y n
  have wt : b.weight = a.weight s := by simp [Profiles.weight,weight,e,column]
  rw [wt] at fit
  refine ⟨T.lcm id,.inr ⟨T,fit,rfl⟩,a.repeat_picks ?_⟩
  intro i
  by_cases l : i < m
  · have r := b.from_lengths h ⟨i,l⟩
    simpa only [e,column,Nat.zero_mul,Nat.add_zero] using r
  exact iff_of_false (fun c => l (a.bound _ _ c)) (fun c => l (a.bound _ _ c))

theorem rotate (outside : ∀ t ≥ s, a.pick t = 0 ∨ a.pick t = m)
    (t : ℕ) (st : s ≤ t) (i : ℕ) (lt : i < m) :
    a.bit (t+1) i ↔ a.bit t ((i+1)%m) := by
  rw [a.step]
  rcases lt_or_eq_of_le (show i+1 ≤ m by omega) with l | e
  · have := outside t st
    rw [Nat.mod_eq_of_lt l,or_iff_left (by omega : i+1 ≠ a.pick t)]
  rw [e,Nat.mod_self,a.zero,or_iff_right (fun b => (lt_irrefl m) (a.bound _ _ b))]
  have := outside t st
  have := a.width_pos
  omega

theorem pure (outside : ∀ t ≥ s, a.pick t = 0 ∨ a.pick t = m) :
    ∀ i, a.pick (s+i+m*p) = a.pick (s+i) := by
  have word : ∀ t i, i < m → (a.bit (s+t) i ↔ a.bit s ((i+t)%m)) := by
    intro t
    induction t with
    | zero => intro i h; simp [Nat.mod_eq_of_lt h]
    | succ t ih =>
      intro i h
      rw [← Nat.add_assoc,a.rotate outside _ (by omega) _ h,
        ih _ (Nat.mod_lt _ a.width_pos),Nat.mod_add_mod]
      rw [show i+1+t=i+(t+1) by omega]
  apply a.repeat_picks
  intro i
  by_cases h : i < m
  · simpa [Nat.mod_eq_of_lt h] using word (m*p) i h
  exact iff_of_false (fun c => h (a.bound _ _ c)) (fun c => h (a.bound _ _ c))

theorem earlier {k u d : ℕ} (pos : 0 < d)
    (h : ∀ i, a.pick (s+i+d) = a.pick (s+i))
    (later : ∀ i, a.pick (u+i+k) = a.pick (u+i)) :
    ∀ i, a.pick (s+i+k) = a.pick (s+i) := by
  have jump (x : ℕ) (l : s ≤ x) (t : ℕ) : a.pick (x+t*d) = a.pick x := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := h (x+t*d-s)
      rw [Nat.add_sub_of_le (show s ≤ x+t*d by omega)] at e
      rw [Nat.succ_mul,← Nat.add_assoc,e,ih]
  intro i
  have e := later (s+i+u*d-u)
  have c := Nat.le_mul_of_pos_right u pos
  rw [Nat.add_sub_of_le (show u ≤ s+i+u*d by omega),
    show s+i+u*d+k=s+i+k+u*d by omega,jump _ (by omega),jump _ (by omega)] at e
  exact e

theorem corrected (weight_eq : ∀ t, a.weight t = z) :
    ∃ s ≤ m^5*p, ∃ k, Factor m z k ∧ ∀ i, a.pick (s+i+k*p) = a.pick (s+i) := by
  obtain ⟨s,le,w⟩ := a.plateau (m*m)
  have g := a.forever w
  refine ⟨s,by rw [show m^5*p = m*m*m*(m*m*p) by ring];exact le,?_⟩
  by_cases inside : ∃ t ≥ s, 0 < a.pick t ∧ a.pick t < m
  · obtain ⟨u,lu,pos,lt⟩ := inside
    have gu : a.good (fun v => u ≤ v) := fun _ h _ e => g _ (lu.trans h) _ (lu.trans e)
    obtain ⟨k,fit,eq⟩ := a.interior gu pos lt
    rw [weight_eq] at fit
    obtain ⟨σ,h⟩ := a.returns g
    exact ⟨k,fit,a.earlier (Nat.mul_pos (orderOf_pos σ) a.period_pos) h eq⟩
  refine ⟨m,.inl rfl,a.pure ?_⟩
  intro t st
  have := a.cap t
  by_contra bad
  exact inside ⟨t,st,by omega,by omega⟩

end Stream

namespace Nim
variable {z w p L : ℕ}

/-- A common period bounded by the corrected formula. Here z and w may
be any positive integer bounds with forbidden deviations strictly between
−z and w. The seed is any injective initial list. -/
theorem corrected (a : Nim z w p L) :
    ∃ b ≤ a.start + (z+w)^5*p, ∃ k, 0 < k ∧ Factor (z+w) z k ∧ a.additive b (k*p) := by
  obtain ⟨s,le,k,fit,h⟩ := a.stream.corrected a.weight
  exact ⟨_,Nat.add_le_add_left le _,k,factor_pos a.stream.width_pos fit,fit,a.translate h⟩

end Nim
end
end Mex
