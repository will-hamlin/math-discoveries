import Plateau

/-!
When no pair gains a common appointment, the step is a single permutation
on that family of states. Append m to the list of choices as a sentinel.
The successor of a choice reads its predecessor. Every other slot just shifts.
-/
namespace Mex
open scoped Classical
noncomputable section
variable {m p x t : ℕ}

/-- Source slot for output i. -/
def source (F : ℕ → Prop) (i : ℕ) : ℕ :=
  if F (i+1) then Nat.findGreatest F i else i+1

theorem source_lt {F : ℕ → Prop} (last : F m) (i : Fin m) : source F i < m := by
  unfold source
  split
  · have := Nat.findGreatest_le (P := F) i
    omega
  · next no =>
    have ne : i.val+1 ≠ m := fun e => no (e.symm ▸ last)
    omega

theorem source_mark {F : ℕ → Prop} (first : F 0) (i : ℕ) :
    F (source F i) ↔ F (i+1) := by
  unfold source
  split
  · next h => exact iff_of_true (Nat.findGreatest_spec (Nat.zero_le i) first) h
  · rfl

theorem source_ne {F : ℕ → Prop} (first : F 0) {i j : ℕ} (lt : i < j) :
    source F i ≠ source F j := by
  intro e
  have same : F (i+1) ↔ F (j+1) := by
    rw [← source_mark first i,← source_mark first j,e]
  by_cases h : F (i+1)
  · rw [source,source,if_pos h,if_pos (same.mp h)] at e
    have := Nat.findGreatest_le (P := F) i
    have := Nat.le_findGreatest (show i+1 ≤ j by omega) h
    omega
  · rw [source,source,if_neg h,if_neg (mt same.mpr h)] at e
    omega

def routing {F : ℕ → Prop} (first : F 0) (last : F m) : Equiv.Perm (Fin m) :=
  let g := fun i : Fin m => (⟨source F i,source_lt last i⟩ : Fin m)
  have inj : Function.Injective g := by
    intro i j eq
    have e : source F i = source F j := congrArg Fin.val eq
    rcases lt_trichotomy i.val j.val with lt | h | gt
    · exact False.elim (source_ne first lt e)
    · exact Fin.ext h
    · exact False.elim (source_ne first gt e.symm)
  Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩

namespace Stream
variable (a : Stream m p) {P : ℕ → Prop}

def marked (P : ℕ → Prop) (x : ℕ) :=
  x = 0 ∨ x = m ∨ ∃ t, P t ∧ a.pick t = x

theorem active_mark (ht : P t) : a.marked P (a.pick t) :=
  .inr (.inr ⟨t,ht,rfl⟩)

theorem prefix_on_marks (g : a.good P)
    (phase : ∀ t, P t → ∀ s, P s → t % p = s % p)
    (ht : P t) (hx : a.marked P x) : a.bit t x ↔ x < a.pick t := by
  rcases hx with rfl | rfl | ⟨s,hs,rfl⟩
  · exact a.zero _
  · exact iff_of_false (fun h => (lt_irrefl _) (a.bound _ _ h)) (not_lt.mpr (a.cap t))
  constructor
  · intro h
    rcases lt_trichotomy (a.pick s) (a.pick t) with lt | eq | gt
    · exact lt
    · rw [eq] at h
      exact False.elim (a.vacant _ h)
    · exact False.elim (g t ht s hs (phase _ ht _ hs) gt h)
  · exact a.smaller t s (phase _ ht _ hs)

theorem route (g : a.good P)
    (phase : ∀ t, P t → ∀ s, P s → t % p = s % p) :
    ∃ σ : Equiv.Perm (Fin m), ∀ t, P t → ∀ i : Fin m, a.bit (t+1) i ↔ a.bit t (σ i) := by
  have first : a.marked P 0 := .inl rfl
  have last : a.marked P m := .inr (.inl rfl)
  refine ⟨routing first last,?_⟩
  intro t ht i
  change a.bit (t+1) i ↔ a.bit t (source (a.marked P) i)
  rw [step]
  by_cases h : a.marked P (i.val+1)
  · rw [a.prefix_on_marks g phase ht h, a.prefix_on_marks g phase ht
      ((source_mark first _).mpr h),source,if_pos h]
    have le := Nat.findGreatest_le (P := a.marked P) i.val
    by_cases c : a.pick t ≤ i.val
    · have := Nat.le_findGreatest c (a.active_mark ht)
      omega
    · omega
  · have ne : i.val+1 ≠ a.pick t := fun e => h (e.symm ▸ a.active_mark ht)
    rw [source,if_neg h,or_iff_left ne]

/-- Compose one fixed permutation per phase over a whole input period. -/
theorem block (g : a.good P) (s : ℕ) (Q : ℕ → Prop)
    (inside : ∀ i, Q i → ∀ h < p, P (s+i*p+h)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, Q i → ∀ x : Fin m,
      a.bit (s+(i+1)*p) x ↔ a.bit (s+i*p) (σ x) := by
  have aux : ∀ n ≤ p, ∃ σ : Equiv.Perm (Fin m), ∀ i, Q i → ∀ x : Fin m,
      a.bit (s+i*p+n) x ↔ a.bit (s+i*p) (σ x) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨1,fun _ _ _ => Iff.rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨σ,hσ⟩ := ih (by omega)
      let R := fun t => P t ∧ t % p = (s+n) % p
      have gr : a.good R := fun t ht u hu => g t ht.1 u hu.1
      obtain ⟨τ,hτ⟩ := a.route gr (fun _ ht _ hu => ht.2.trans hu.2.symm)
      refine ⟨σ*τ,?_⟩
      intro i hi x
      have ht : R (s+i*p+n) := ⟨inside i hi n hn, phase_add (phase_mul p s i) n⟩
      exact (hτ _ ht x).trans (hσ i hi (τ x))
  obtain ⟨σ,hσ⟩ := aux p le_rfl
  refine ⟨σ,fun i hi x => ?_⟩
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact hσ i hi x

end Stream
end
end Mex
