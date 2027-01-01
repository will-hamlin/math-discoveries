import Seed

/-! The occupied offsets in the moving interval form an m-bit word of
constant weight z. We use natural coordinates for the bits and integer
deviations for exclusions. -/
namespace Mex

namespace Stream
open Finset
open scoped Classical
noncomputable section
variable {m p : ℕ}
def weight (a : Stream m p) (t : ℕ) :=
  ((univ : Finset (Fin m)).filter fun i : Fin m => a.bit t i).card
end
end Stream

namespace Nim
open Finset
open scoped Classical
noncomputable section
variable {z w p L n t y i j u x : ℕ} (a : Nim z w p L)

def delay (t : ℕ) := a.val t + z - t
def used (t x : ℕ) := ∃ i < t, a.val i+z = t+x

theorem value (b : a.start ≤ t) : t+a.delay t = a.val t+z := by
  rw [delay,Nat.add_sub_of_le (a.limits_val b).1]

theorem short (b : a.start ≤ t) (h : a.used t x) : x < z+w := by
  obtain ⟨i,lt,e⟩ := h
  have := a.history_high b lt
  omega

theorem empty (b : a.start ≤ t) : ¬ a.used t (a.delay t) := by
  rintro ⟨i,lt,e⟩
  rw [a.value b] at e
  exact (ne_of_lt lt) (a.unique (Nat.add_right_cancel e))

theorem due (b : a.start ≤ t) : a.used t 0 ↔ 0 < a.delay t := by
  have h := a.base b
  have e := a.value b
  constructor
  · intro u
    by_contra l
    have k : a.delay t = 0 := by omega
    exact a.empty b (k.symm ▸ u)
  intro pos
  by_contra bad
  have f : a.fresh t (t-z) := fun i hi ve => bad ⟨i,hi,by omega⟩
  have := (a.limits _ _ (a.greedy t h.1 (t-z) (by omega) f)).1
  omega

theorem update (b : a.start ≤ t) :
    a.used (t+1) x ↔ a.used t (x+1) ∨ x+1 = a.delay t := by
  have := a.value b
  constructor
  · rintro ⟨i,lt,e⟩
    by_cases eq : i=t
    · subst i;right;omega
    exact .inl ⟨i,by omega,by omega⟩
  · rintro (⟨i,lt,e⟩ | e)
    · exact ⟨i,by omega,by omega⟩
    exact ⟨t,by omega,by omega⟩

theorem booked (bt : a.start ≤ t) (bu : a.start ≤ u)
    (phase : t%p=u%p) (lt : a.delay u < a.delay t) : a.used t (a.delay u) := by
  have a₁ := a.value bt
  have a₂ := a.value bu
  have b := a.base bt
  let i := t+a.delay u-z
  have e : i+z=t+a.delay u := by unfold i;omega
  by_contra bad
  have f : a.fresh t i := fun j hj y => bad ⟨j,hj,by omega⟩
  have v := a.greedy t b.1 i (by omega) f
  rw [a.same_ban phase, show (i : ℤ)-t=(a.val u : ℤ)-u by omega] at v
  exact a.legal u (a.base bu).1 v

def stream : Stream (z+w) p where
  bit i := a.used (a.start+i)
  pick i := a.delay (a.start+i)
  period_pos := a.pos
  width_pos := Nat.add_pos_left a.low _
  cap i := by
    have := (a.limits_val (show a.start ≤ a.start+i by omega)).2
    unfold delay
    omega
  zero _ := a.due (by omega)
  bound _ _ := a.short (by omega)
  vacant _ := a.empty (by omega)
  smaller t u h := a.booked (by omega) (by omega) (by
    rw [Nat.add_comm a.start t,Nat.add_comm a.start u]; exact phase_add h _)
  step _ _ := by rw [← Nat.add_assoc]; exact a.update (by omega)

theorem weight (i : ℕ) : a.stream.weight i = z := by
  let t := a.start+i
  have b : a.start ≤ t := by unfold t;omega
  have h := (a.base b).2.1
  let S := (univ : Finset (Fin (z+w))).filter fun x : Fin (z+w) => a.used t x
  let g := fun x : Fin (z+w) => t-z+x.val
  have inj : Function.Injective g := by intro x y e;unfold g at e;exact Fin.ext (by omega)
  have disj : Disjoint (range (t-z)) (S.image g) := by
    rw [disjoint_left]
    intro x hx hg
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    have := mem_range.mp hx
    unfold g at this
    omega
  have e : (range t).image a.val = range (t-z) ∪ S.image g := by
    ext y
    rw [mem_union,mem_range]
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      by_cases l : a.val j < t-z
      · exact .inl l
      have used : a.used t (a.val j+z-t) := ⟨j,mem_range.mp hj,by omega⟩
      let v : Fin (z+w) := ⟨_,a.short b used⟩
      exact .inr (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,used⟩,by
        change t-z+(a.val j+z-t) = _;omega⟩)
    · rintro (lo | hy)
      · by_contra bad
        have f : a.fresh t y := fun j hj eq => bad (mem_image.mpr ⟨j,mem_range.mpr hj,eq⟩)
        have := a.fresh_low b f
        omega
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨j,lt,e⟩ := (mem_filter.mp hv).2
      exact mem_image.mpr ⟨j,mem_range.mpr lt,by unfold g;omega⟩
  have card := congrArg Finset.card e
  rw [card_image_of_injective _ a.unique,card_range,card_union_of_disjoint disj,
    card_range,card_image_of_injective _ inj] at card
  change S.card = z
  omega

def additive (b d : ℕ) := ∀ n ≥ b, a.val (n+d) = a.val n + d

theorem translate {s d : ℕ} (h : ∀ i, a.stream.pick (s+i+d) = a.stream.pick (s+i)) :
    a.additive (a.start+s) d := by
  intro n l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : a.delay (a.start+(s+i+d)) = a.delay (a.start+(s+i)) := h i
  have := a.value (show a.start ≤ a.start+(s+i+d) by omega)
  have := a.value (show a.start ≤ a.start+(s+i) by omega)
  rw [Nat.add_assoc a.start s i,Nat.add_assoc a.start (s+i) d]
  omega

theorem periodic :
    ∃ b ≤ a.start + (z+w)^5*p, ∃ k, 0 < k ∧ k ≤ landau (z+w) ∧ a.additive b (k*p) := by
  obtain ⟨s,h,σ,r⟩ := a.stream.periodic
  refine ⟨_,?_,_,orderOf_pos σ,order_bound σ,a.translate r⟩
  have e : (z+w)^5*p = (z+w)*(z+w)*(z+w)*((z+w)*(z+w)*p) := by ring
  rw [e]
  exact Nat.add_le_add_left h _

end
end Nim
end Mex
