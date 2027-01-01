import Window
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.ModEq

/-!
View each slot in a periodic orbit as a binary sequence, observed once per
input period. The rotations of a slot profile must themselves occur.
-/
namespace Mex
open Finset Function
open scoped Classical
noncomputable section

abbrev Word := ℕ → Prop
def slide (s : Word) : Word := fun n => s (n+1)
def lengthOf (s : Word) := minimalPeriod slide s

theorem slide_apply (s : Word) (i j : ℕ) : slide^[i] s j = s (j+i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',slide,ih,show j+1+i=j+(i+1) by omega]

theorem slide_cycle {s : Word} {k : ℕ} : lengthOf s ∣ k ↔ ∀ n, s (n+k) ↔ s n := by
  rw [lengthOf,← isPeriodicPt_iff_minimalPeriod_dvd]
  change (slide^[k] s = s) ↔ _
  rw [funext_iff]
  simp only [slide_apply,eq_iff_iff]

theorem slide_mod {s : Word} {j i : ℕ} (h : i % lengthOf s = j % lengthOf s) :
    s i ↔ s j := by
  have e : slide^[i] s = slide^[j] s := by
    rw [← iterate_mod_minimalPeriod_eq (f := slide) (x := s) (n := i),
        ← iterate_mod_minimalPeriod_eq (f := slide) (x := s) (n := j)]
    exact congrArg (fun k => slide^[k] s) h
  have t := congrFun e 0
  simpa only [slide_apply,Nat.zero_add,eq_iff_iff] using t

theorem constant_of_one {s : Word} (h : lengthOf s = 1) (i : ℕ) : s i ↔ s 0 :=
  slide_mod (by rw [h];omega)

structure Profiles (m : ℕ) where
  word : Fin m → Word
  turns : ∀ i n, ∃ j, word j = slide^[n] (word i)
  cyc : ∀ i, word i ∈ periodicPts slide

namespace Profiles
variable {m d k : ℕ} (b : Profiles m)

def size (i : Fin m) := lengthOf (b.word i)
def lengths := (univ.image b.size).erase 1
def group (d : ℕ) := univ.filter (fun i : Fin m => b.size i = d)
def weight := (univ.filter (fun i : Fin m => b.word i 0)).card

theorem size_pos (i : Fin m) : 0 < b.size i :=
  minimalPeriod_pos_of_mem_periodicPts (b.cyc i)

theorem mem_lengths : d ∈ b.lengths ↔ 1 < d ∧ ∃ i, b.size i = d := by
  simp only [lengths,mem_erase,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨ne,i,rfl⟩
    have := b.size_pos i
    exact ⟨by omega,i,rfl⟩
  · exact fun h => ⟨by have := h.1;omega,h.2⟩

theorem mem_group {i : Fin m} : i ∈ b.group d ↔ b.size i = d := by
  simp [group]

theorem turn (i : Fin m) (n : ℕ) :
    ∃ j, b.size j = b.size i ∧ b.word j = slide^[n] (b.word i) := by
  obtain ⟨j,h⟩ := b.turns i n
  refine ⟨j,?_,h⟩
  unfold size lengthOf
  rw [h]
  exact minimalPeriod_apply_iterate (b.cyc i) n

theorem two_colors (i : Fin m) (h : 1 < b.size i) :
    (∃ j, b.word j 0 ∧ b.size j = b.size i) ∧
    (∃ j, ¬ b.word j 0 ∧ b.size j = b.size i) := by
  have aux (P : Prop) (same : ∀ j, b.size j = b.size i → (b.word j 0 ↔ P)) : False := by
    have all : ∀ n, b.word i n ↔ P := by
      intro n
      obtain ⟨j,e,u⟩ := b.turn i n
      have r := same j e
      rwa [u,slide_apply,Nat.zero_add] at r
    have dvd : lengthOf (b.word i) ∣ 1 := slide_cycle.mpr
      (fun n => (all (n+1)).trans (all n).symm)
    have : b.size i ≤ 1 := Nat.le_of_dvd (by decide) dvd
    omega
  constructor
  · by_contra bad
    exact aux False (fun j e => iff_false_intro (fun x => bad ⟨j,x,e⟩))
  · by_contra bad
    exact aux True (fun j e => iff_true_intro (by by_contra h;exact bad ⟨j,h,e⟩))

theorem number : b.lengths.card ≤ min b.weight (m-b.weight) := by
  let P := fun i : Fin m => b.word i 0
  have c : (univ.filter P).card + (univ.filter (fun i => ¬ P i)).card = m := by
    simpa using card_filter_add_card_filter_not (s := univ) P
  have sub : b.lengths ⊆ (univ.filter P).image b.size := by
    intro d hd
    obtain ⟨h,i,rfl⟩ := b.mem_lengths.mp hd
    obtain ⟨j,hj,e⟩ := (b.two_colors i h).1
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,e⟩
  have sub' : b.lengths ⊆ (univ.filter (fun i => ¬P i)).image b.size := by
    intro d hd
    obtain ⟨h,i,rfl⟩ := b.mem_lengths.mp hd
    obtain ⟨j,hj,e⟩ := (b.two_colors i h).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,e⟩
  have g := (card_le_card sub').trans card_image_le
  exact le_min ((card_le_card sub).trans card_image_le)
    (show b.lengths.card ≤ m-(univ.filter P).card by omega)

def rotates (i : Fin m) := (range (b.size i)).image fun n => slide^[n] (b.word i)

theorem count_rotates (i : Fin m) : (b.rotates i).card = b.size i := by
  rw [rotates,card_image_of_injOn,card_range]
  intro n hn j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (show n < minimalPeriod slide (b.word i) from mem_range.mp hn)
    (show j < minimalPeriod slide (b.word i) from mem_range.mp hj)).mp e

theorem pool (i : Fin m) : b.rotates i ⊆ (b.group (b.size i)).image b.word := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨z,e,h⟩ := b.turn i j
  exact mem_image.mpr ⟨z,b.mem_group.mpr e,h⟩

theorem cost (h : d ∈ b.lengths) : d ≤ (b.group d).card := by
  obtain ⟨_,i,rfl⟩ := b.mem_lengths.mp h
  have c := (card_le_card (b.pool i)).trans card_image_le
  rwa [count_rotates] at c

theorem total : (∑ d ∈ b.lengths, (b.group d).card) =
    (univ.filter (fun i : Fin m => b.size i ∈ b.lengths)).card :=
  sum_card_fiberwise_eq_card_filter univ b.lengths b.size

theorem fit : (∑ d ∈ b.lengths, d) ≤ m := by
  apply (sum_le_sum (fun _ h => b.cost h)).trans
  rw [b.total]
  simpa using card_filter_le univ (fun i : Fin m => b.size i ∈ b.lengths)

theorem full (sq : (∑ d ∈ b.lengths, d) = m) :
    (∀ i, 1 < b.size i) ∧
      ∀ i j, b.size i = b.size j → b.word j ∈ b.rotates i := by
  have up : (∑ d ∈ b.lengths, (b.group d).card) ≤ m := by
    rw [b.total]
    simpa using card_filter_le univ (fun i : Fin m => b.size i ∈ b.lengths)
  have eq := le_antisymm up (sq.ge.trans (sum_le_sum (fun _ h => b.cost h)))
  have each : ∀ i, b.size i ∈ b.lengths := by
    rw [b.total] at eq
    have H := eq_of_subset_of_card_le
      (filter_subset (fun i : Fin m => b.size i ∈ b.lengths) univ) (by simp [eq])
    intro i
    exact (mem_filter.mp (H.symm ▸ mem_univ i :
      i ∈ univ.filter (fun j : Fin m => b.size j ∈ b.lengths))).2
  refine ⟨fun i => (b.mem_lengths.mp (each i)).1,?_⟩
  intro i j same
  have c : (b.group (b.size i)).card ≤ b.size i := by
    by_contra h
    have lt : (∑ d ∈ b.lengths, d) < ∑ d ∈ b.lengths, (b.group d).card :=
      sum_lt_sum (fun _ hv => b.cost hv) ⟨_,each i,lt_of_not_ge h⟩
    omega
  have e := eq_of_subset_of_card_le (b.pool i) (by
    rw [count_rotates]; exact card_image_le.trans c)
  rw [e]
  exact mem_image.mpr ⟨j,b.mem_group.mpr same.symm,rfl⟩

end Profiles
end
end Mex
