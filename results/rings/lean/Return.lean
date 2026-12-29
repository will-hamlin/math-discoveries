import Bound
import Least

/-! Every positive period ends with one winning length and two losing
lengths. This proves the existence of infinitely many wins and losses,
and forces the shortest period to grow with the capacity. -/
namespace Rings
open Rooms Classical
noncomputable section
variable {m p d : Nat}

theorem back_one (hm : 0 < m) (d : Nat) :
    previous (orbit m (d+1)) = orbit m d :=
  recover (run_ok (seed_ok hm) d)

/-- There can be no point outside the ideal of the full pair. -/
theorem no_omissions (p : Tip m) : ¬(previous (seed m)).1 p :=
  fun h => h.1.2 ⟨filled,rfl,le_all _⟩

theorem least_single {a : Labels m} {i : Fin m} (u : a ≠ empty)
    (h : Below a (fun j => j=i)) : a = (fun j => j=i) := by
  obtain ⟨j,hj⟩ := present.mp u
  have e : j=i := h j hj
  subst j
  exact under_eq h (fun k hk => (show k=i from hk).symm ▸ hj)

/-- A pair of identical singletons lies below no disjoint partition,
and has no strictly smaller pair of nonempty sets. -/
theorem back_single (i : Fin m) : (previous (previous (seed m))).1 (seedPair i) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact ⟨present.mpr ⟨i,rfl⟩,present.mpr ⟨i,rfl⟩⟩
  · rintro ⟨q,hq,_⟩
    exact no_omissions q hq
  · rintro ⟨q,hq,l⟩
    exact hq.2.2 i (l.1 i rfl) (l.2 i rfl)
  · intro q hq l
    exact Prod.ext (least_single hq.1.1.1 l.1) (least_single hq.1.1.2 l.2)

theorem contains_seed (hm : 0 < m) (d : Nat) (i : Fin m)
    (h : layer d (seedPair i)) : First (ring (d+1)) m := by
  rw [first_iff (by omega),Nat.add_sub_cancel]
  have t := (by_max hm d _).mp h
  exact ⟨i,⟨t.1,fun _ => rfl⟩,fun q hq l => t.2 q hq.1 l⟩

theorem dominates_seed (hm : 0 < m) (d : Nat) (h : First (ring (d+1)) m) :
    ∃ i : Fin m, ∃ q, layer d q ∧ Le (seedPair i) q := by
  rw [first_iff (by omega),Nat.add_sub_cancel] at h
  obtain ⟨i,h⟩ := h
  obtain ⟨q,t,l⟩ := above h.1.1
  exact ⟨i,q,(by_max hm d q).mpr t,l⟩

theorem ending (hm : 0 < m) (h : orbit m (d+3) = seed m) :
    First (ring (d+1)) m ∧ ¬First (ring (d+2)) m ∧ ¬First (ring (d+3)) m := by
  have h₁ := back_one hm (d+2)
  rw [h] at h₁
  have h₂ := back_one hm (d+1)
  rw [←h₁] at h₂
  refine ⟨contains_seed hm d ⟨0,hm⟩ ?_,?_,?_⟩
  · rw [←first_half,←h₂]
    exact back_single _
  · intro w
    obtain ⟨_,q,hq,_⟩ := dominates_seed hm (d+1) w
    rw [←first_half,←h₁] at hq
    exact no_omissions _ hq
  · intro w
    obtain ⟨i,q,hq,l⟩ := dominates_seed hm (d+2) w
    rw [←first_half,h] at hq
    exact hq.2.2 i (l.1 i rfl) (l.2 i rfl)

def Period (m p : Nat) := ∀ n, 0 < n → (First (ring (n+p)) m ↔ First (ring n) m)

theorem Period.times (h : Period m p) (k n : Nat) (hn : 0 < n) :
    First (ring (n+k*p)) m ↔ First (ring n) m := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]

theorem from_one (hm : 0 < m) (h : Eventually m p) : Period m p := by
  obtain ⟨c,t⟩ := h
  obtain ⟨k,hk,g⟩ := pure_period hm
  have per : Period m k := g
  intro n hn
  have hc : c ≤ c*k := Nat.le_mul_of_pos_right _ hk
  rw [←per.times c (n+p) (by omega),←per.times c n hn,show n+p+c*k=n+c*k+p by omega,
      t _ (by omega)]

theorem common (hm : 0 < m) (hp : 0 < p) :
    ∃ k, 0 < k ∧ 3 ≤ k*p ∧ orbit m (k*p) = seed m := by
  obtain ⟨j,hj,r⟩ := repeats (seed_ok hm)
  have loop (i : Nat) : orbit m (j*i) = seed m := by
    induction i with
    | zero => rw [Nat.mul_zero]; rfl
    | succ i ih =>
      rw [Nat.mul_succ,Nat.add_comm]
      exact (r (j*i)).trans ih
  have hprod : 0 < j*p := Nat.mul_pos hj hp
  refine ⟨3*j,by omega,by rw [Nat.mul_assoc]; omega,?_⟩
  rw [Nat.mul_comm 3 j,Nat.mul_assoc,loop]

theorem suffix (hm : 0 < m) (hp : 0 < p) (h : Eventually m p) :
    m+2 ≤ p ∧ First (ring (p-2)) m ∧ ¬First (ring (p-1)) m ∧ ¬First (ring p) m := by
  have g := from_one hm h
  obtain ⟨k,hk,le,w⟩ := common hm hp
  have eq : k*p=k*p-3+3 := by omega
  rw [eq] at w
  obtain ⟨a,b,c⟩ := ending hm w
  have bound : 2 < p := by
    by_cases he : p=1
    · have u := (g (k*p-3+1) (by omega)).mpr a
      rw [show k*p-3+1+p=k*p-3+2 by omega] at u
      exact (b u).elim
    by_cases he' : p=2
    · have u := (g (k*p-3+1) (by omega)).mpr a
      rw [show k*p-3+1+p=k*p-3+3 by omega] at u
      exact (c u).elim
    omega
  have mul : (k-1)*p=k*p-p := by rw [Nat.sub_mul,Nat.one_mul]
  have lp : p ≤ k*p := Nat.le_mul_of_pos_left _ hk
  have fa := g.times (k-1) (p-2) (by omega)
  have fb := g.times (k-1) (p-1) (by omega)
  have fc := g.times (k-1) p hp
  rw [show p-2+(k-1)*p=k*p-3+1 by omega] at fa
  rw [show p-1+(k-1)*p=k*p-3+2 by omega] at fb
  rw [show p+(k-1)*p=k*p-3+3 by omega] at fc
  have lo := capacity (fa.mp a)
  exact ⟨by omega,fa.mp a,fun h => b (fb.mpr h),fun h => c (fc.mpr h)⟩

end
end Rings
