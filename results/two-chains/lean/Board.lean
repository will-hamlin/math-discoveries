import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! Two chains, no extra points. Indices on both chains start at zero.
Cross i j means that d_j is strictly below c_i. -/

namespace TwoChains
open Finset
open scoped Classical
noncomputable section

abbrev Point := Sum ℕ ℕ
abbrev Cross := ℕ → ℕ → Prop

def Valid (R : Cross) : Prop :=
  ∀ ⦃i j k l⦄, R i j → i ≤ k → l ≤ j → R k l

def lt (R : Cross) : Point → Point → Prop
  | .inl i, .inl k => i < k
  | .inr j, .inr l => j < l
  | .inr j, .inl i => R i j
  | .inl _, .inr _ => False

variable {R : Cross} {i j k l m n u v : ℕ}

theorem strict_order (h : Valid R) :
    (∀ a, ¬lt R a a) ∧ (∀ a b c, lt R a b → lt R b c → lt R a c) := by
  constructor
  · rintro (a|a) <;> simp [lt]
  rintro (a|a) (b|b) (c|c) <;> simp only [lt] <;> intro l r
  · omega
  · contradiction
  · contradiction
  · contradiction
  · exact h l r.le le_rfl
  · contradiction
  · exact h r le_rfl l.le
  · omega

def stays (R : Cross) (z x : Point) : Prop := z ≠ x ∧ ¬lt R z x
def position (R : Cross) (m n : ℕ) : Set Point :=
  {x | stays R (.inl m) x ∧ stays R (.inr n) x}

@[simp] theorem c_mem : Sum.inl i ∈ position R m n ↔ i < m ∧ ¬ R i n := by
  simp [position,stays,lt];omega

@[simp] theorem d_mem : Sum.inr j ∈ position R m n ↔ j < n := by
  simp [position,stays,lt];omega

def Move (R : Cross) (m n u v : ℕ) :=
  (u < m ∧ ¬R u n ∧ v = n) ∨ (v < n ∧ u = m)

def take (R : Cross) (m n : ℕ) (z : Point) :=
  {x | x ∈ position R m n ∧ stays R z x}

theorem from_left (a : Sum.inl i ∈ position R m n) :
    take R m n (.inl i) = position R i n := by
  have := c_mem.mp a
  ext x
  cases x with
  | inl b =>
    by_cases e : R b n <;> simp [take,stays,lt,e]
    omega
  | inr b => simp [take,stays,lt]

theorem from_right (h : Valid R) (a : Sum.inr j ∈ position R m n) :
    take R m n (.inr j) = position R m j := by
  have l := d_mem.mp a
  ext x
  cases x with
  | inl i =>
    have e : R i n → R i j := fun f => h f le_rfl l.le
    simp [take,stays,lt]; tauto
  | inr b => simp [take,stays,lt];omega

theorem exact_moves (h : Valid R) (P : Set Point) :
    (∃ z ∈ position R m n, take R m n z = P) ↔
    (∃ u v, Move R m n u v ∧ position R u v = P) := by
  constructor
  · rintro ⟨i|j,a,rfl⟩
    · exact ⟨i,n,.inl ⟨(c_mem.mp a).1,(c_mem.mp a).2,rfl⟩,(from_left a).symm⟩
    · exact ⟨m,j,.inr ⟨d_mem.mp a,rfl⟩,(from_right h a).symm⟩
  · rintro ⟨u,v,(⟨l,b,rfl⟩|⟨l,rfl⟩),rfl⟩
    · have a := c_mem.mpr (show u < m ∧ ¬R u v from ⟨l,b⟩)
      exact ⟨_,a,from_left a⟩
    · have a : Sum.inr v ∈ position R u n := d_mem.mpr l
      exact ⟨_,a,from_right h a⟩

theorem missing (s : Finset ℕ) : ∃ t, t ∉ s := by
  exact ⟨s.sup id + 1,fun h => (Nat.not_succ_le_self _) (le_sup (f := id) h)⟩

def mex (s : Finset ℕ) := Nat.find (missing s)

theorem excluded (s : Finset ℕ) : mex s ∉ s := Nat.find_spec (missing s)

theorem covered {s : Finset ℕ} (l : k < mex s) : k ∈ s :=
  by_contra fun a => (not_le_of_gt l) (Nat.find_min' (missing s) a)

def lefts (R : Cross) (m n : ℕ) := (range m).filter (fun i => ¬R i n)

def grundy (R : Cross) (m n : ℕ) : ℕ :=
  mex (((lefts R m n).attach.image (fun i => grundy R i.val n)) ∪
    ((range n).attach.image (fun j => grundy R m j.val)))
termination_by m + n
decreasing_by
  · have := mem_range.mp (mem_filter.mp i.property).1;omega
  · have := mem_range.mp j.property;omega

def sees (R : Cross) (m n k : ℕ) :=
  ∃ u v, Move R m n u v ∧ grundy R u v = k

theorem options : k ∈ (((lefts R m n).attach.image (fun i => grundy R i.val n)) ∪
    ((range n).attach.image (fun j => grundy R m j.val))) ↔ sees R m n k := by
  rw [mem_union]
  constructor
  · rintro (a|b)
    · obtain ⟨⟨i,hi⟩,_,rfl⟩ := mem_image.mp a
      exact ⟨i,n,.inl ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩,rfl⟩
    · obtain ⟨⟨j,hj⟩,_,rfl⟩ := mem_image.mp b
      exact ⟨m,j,.inr ⟨mem_range.mp hj,rfl⟩,rfl⟩
  · rintro ⟨u,v,(⟨l,b,rfl⟩|⟨l,rfl⟩),rfl⟩
    · exact .inl (mem_image.mpr ⟨⟨u,mem_filter.mpr ⟨mem_range.mpr l,b⟩⟩,
        mem_attach _ _,rfl⟩)
    · exact .inr (mem_image.mpr ⟨⟨v,mem_range.mpr l⟩,mem_attach _ _,rfl⟩)

theorem no_same : ¬sees R m n (grundy R m n) := by
  generalize e : grundy R m n = g
  rw [grundy] at e
  rw [← options, ← e]
  exact excluded _

theorem smaller (h : k < grundy R m n) : sees R m n k := by
  rw [← options]
  rw [grundy] at h
  exact covered h

end
end TwoChains
