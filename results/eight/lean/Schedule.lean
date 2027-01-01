import Tracks

namespace Mex.Plan
open Finset
open scoped Classical
noncomputable section
variable {p z d h n i r j k t : ℕ} {S : Finset ℕ}

theorem build (long : ∀ d ∈ S, 2 ≤ d) (capacity : (∑ d ∈ S, d) ≤ p)
    (low : S.card ≤ z) (high : z+S.card ≤ p) : Nonempty (Plan p z S) := by
  induction S using Finset.induction_on generalizing p z with
  | empty => exact ⟨flat (by omega)⟩
  | @insert d S new ih =>
    have dl := long d (mem_insert_self _ _)
    have prev : ∀ i ∈ S, 2 ≤ i := fun i hi => long i (mem_insert_of_mem hi)
    rw [sum_insert new] at capacity
    rw [card_insert_of_notMem new] at low high
    have cost : 2*S.card ≤ ∑ i ∈ S, i := by
      have e := sum_le_sum (s := S) (f := fun _ => 2) (g := fun i => i) prev
      simpa [Nat.mul_comm] using e
    let h := max 1 (z+S.card-(p-d))
    have hp : 0 < h := by unfold h;omega
    have hl : h < d := by unfold h;omega
    have hz : h ≤ z := by unfold h;omega
    obtain ⟨a⟩ := ih (p := p-d) (z := z-h) prev (by omega)
      (by unfold h;omega) (by unfold h;omega)
    have t : Nonempty (Plan (p-d+d) (z-h+h) (insert d S)) := ⟨attach a new hp hl⟩
    rwa [Nat.sub_add_cancel (by omega : d ≤ p),Nat.sub_add_cancel hz] at t

variable (a : Plan p z S)

theorem onto (l : j < p) : ∃ i < p, a.dest i = j := by
  let f := fun i : Fin p => (⟨a.dest i,a.inside i i.isLt⟩ : Fin p)
  have inj : Function.Injective f := fun i k h =>
    Fin.ext (a.inj i i.isLt k k.isLt (congrArg Fin.val h))
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨j,l⟩
  exact ⟨i,i.isLt,congrArg Fin.val e⟩

def signal (t : ℕ) := a.onAt (t/p) (t%p)
def step (i : ℕ) := p+a.dest i-i
def land (t : ℕ) := t+a.step (t%p)
def emit (t : ℕ) := if a.signal t then a.land t else t
def initial := (range p).filter (a.onAt 0)

theorem rem (n : ℕ) (li : i < p) : (n*p+i)%p = i := by
  rw [Nat.add_comm,phase_mul,Nat.mod_eq_of_lt li]

theorem block_id (n : ℕ) (li : i < p) : (n*p+i)/p = n := by
  have pos : 0 < p := by omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt li,Nat.zero_add]

theorem split_time (p t : ℕ) : (t/p)*p + t%p = t := by
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

theorem signal_at (n : ℕ) (li : i < p) : a.signal (n*p+i) ↔ a.onAt n i := by
  rw [signal,rem _ li,block_id _ li]

theorem land_at (n : ℕ) (li : i < p) :
    a.land (n*p+i) = (n+1)*p+a.dest i := by
  rw [land,rem _ li,step,Nat.succ_mul]
  omega

theorem size_step (li : i < p) : 0 < a.step i ∧ a.step i ≤ p+1 := by
  have := a.forward i li
  unfold step
  omega

theorem no_repeat (pos : 0 < p) (h : a.land t = a.land n) : t=n := by
  have split (v : ℕ) : a.land v = (v/p+1)*p+a.dest (v%p) := by
    rw [← a.land_at _ (Nat.mod_lt _ pos),split_time]
  rw [split,split] at h
  have q := congrArg (·/p) h
  have r := congrArg (·%p) h
  rw [block_id _ (a.inside _ (Nat.mod_lt _ pos)),
    block_id _ (a.inside _ (Nat.mod_lt _ pos))] at q
  rw [rem _ (a.inside _ (Nat.mod_lt _ pos)),
    rem _ (a.inside _ (Nat.mod_lt _ pos))] at r
  have eq := a.inj _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) r
  have l : t/p = n/p := by omega
  exact (split_time p t).symm.trans (by rw [l,eq,split_time])

theorem landed (pos : 0 < p) (t : ℕ) :
    p ≤ a.land t ∧ (a.signal (a.land t) ↔ a.signal t) := by
  obtain ⟨k,i,l,rfl⟩ : ∃ k i, i < p ∧ t=k*p+i :=
    ⟨_,_,Nat.mod_lt _ pos,(split_time p t).symm⟩
  rw [a.land_at k l,a.signal_at _ (a.inside _ l),a.signal_at _ l,Nat.succ_mul]
  exact ⟨by omega,a.advance _ _ l⟩

theorem earlier (pos : 0 < p) (on : a.signal t) (le : p ≤ t) :
    ∃ u < t, a.emit u = t := by
  obtain ⟨n,i,l,rfl⟩ : ∃ n i, i < p ∧ t=n*p+i :=
    ⟨_,_,Nat.mod_lt _ pos,(split_time p t).symm⟩
  cases n with
  | zero => simp at le;omega
  | succ k =>
    obtain ⟨x,lx,rfl⟩ := a.onto l
    have eq := a.land_at k lx
    have yes := (a.landed pos (k*p+x)).2.mp (eq.symm ▸ on)
    exact ⟨k*p+x,by rw [Nat.succ_mul];omega,by rw [emit,if_pos yes,eq]⟩

theorem emit_inj (pos : 0 < p) : Function.Injective a.emit := by
  intro i j h
  unfold emit at h
  split at h <;> split at h
  · exact a.no_repeat pos h
  · next hi hj => exact False.elim (hj (h ▸ (a.landed pos i).2.mpr hi))
  · next hi hj => exact False.elim (hi (h.symm ▸ (a.landed pos j).2.mpr hj))
  · exact h

theorem emit_out (pos : 0 < p) (t : ℕ) : a.emit t ∉ a.initial := by
  intro h
  obtain ⟨lt,b⟩ := mem_filter.mp h
  have l := mem_range.mp lt
  unfold emit at l b
  split at l
  · have := (a.landed pos t).1;omega
  · next no =>
    rw [if_neg no] at b
    apply no
    rw [signal,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]
    exact b

end
end Mex.Plan
