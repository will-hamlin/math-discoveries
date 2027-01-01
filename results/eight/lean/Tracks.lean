import Upper

/-!
Construct a permutation of phases with a contiguous cycle for each requested
length. The signals are shifted every block. At the last site of a d-cycle
each change from one to zero occurs at a block number divisible by d.
-/
namespace Mex
open Finset
open scoped Classical
noncomputable section

structure Plan (p z : ℕ) (S : Finset ℕ) where
  dest : ℕ → ℕ
  onAt : ℕ → ℕ → Prop
  inside : ∀ i < p, dest i < p
  forward : ∀ i < p, dest i ≤ i+1
  inj : ∀ i < p, ∀ j < p, dest i = dest j → i=j
  advance : ∀ n i, i < p → (onAt (n+1) (dest i) ↔ onAt n i)
  count : ((range p).filter (onAt 0)).card = z
  long : ∀ d ∈ S, 2 ≤ d
  known : ∀ i < p, 2 ≤ i+1-dest i → i+1-dest i ∈ S
  mark : ∀ d ∈ S, ∃ i < p, i+1-dest i = d ∧
    (∀ j < p, j+1-dest j = d → j=i) ∧
    (∀ n, onAt n i ∧ ¬ onAt (n+1) i ↔ n%d=0)

namespace Plan
variable {p z d h n i r : ℕ} {S : Finset ℕ}

def flat (le : z ≤ p) : Plan p z ∅ where
  dest i := i
  onAt _ i := i < z
  inside _ lt := lt
  forward _ _ := by omega
  inj _ _ _ _ e := e
  advance _ _ _ := Iff.rfl
  count := by
    exact Eq.trans (congrArg Finset.card (show _ = range z by
      ext i; simp only [mem_filter,mem_range];omega)) (card_range _)
  long _ e := False.elim (notMem_empty _ e)
  known _ _ := by intro;omega
  mark _ e := False.elim (notMem_empty _ e)

def light (d h k : ℕ) := k%d=0 ∨ d < k%d+h

theorem fall (hp : 0 < h) (hl : h < d) :
    light d h n ∧ ¬ light d h (n+1) ↔ n%d = 0 := by
  have b := Nat.mod_lt n (by omega : 0 < d)
  rw [light,light,← Nat.mod_add_mod n d 1]
  by_cases eq : n%d+1=d
  · rw [eq,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show n%d+1 < d by omega)]
    omega

theorem add_count (a : Plan r z S) (hp : 0 < h) (hl : h < d) :
    ((range (r+d)).filter (fun i => if i < r then a.onAt 0 i else
      light d h (0+(r+d-1-i)))).card = z+h := by
  let A := (range r).filter (a.onAt 0)
  let B := Ico r (r+h-1)
  have e : (range (r+d)).filter (fun i => if i < r then a.onAt 0 i else
      light d h (0+(r+d-1-i))) = insert (r+d-1) (A ∪ B) := by
    ext i
    simp only [A,B,mem_filter,mem_range,mem_insert,mem_union,mem_Ico]
    split
    · next l => simp [l,show i < r+d by omega, show i ≠ r+d-1 by omega,
        show ¬ r ≤ i by omega]
    · next l =>
      rw [light,Nat.zero_add,Nat.mod_eq_of_lt (by omega : r+d-1-i < d)]
      by_cases k : a.onAt 0 i <;> simp only [k] <;> omega
  have outside : r+d-1 ∉ A ∪ B := by
    simp only [A,B,mem_union,mem_filter,mem_range,mem_Ico]
    omega
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hi'
    have := mem_range.mp (mem_filter.mp hi).1
    have := (mem_Ico.mp hi').1
    omega
  rw [e,card_insert_of_notMem outside,card_union_of_disjoint dis]
  unfold A B
  rw [a.count,Nat.card_Ico]
  omega

def attach (a : Plan r z S) (new : d ∉ S) (hp : 0 < h) (hl : h < d) :
    Plan (r+d) (z+h) (insert d S) where
  dest i := if i < r then a.dest i else if i+1=r+d then r else i+1
  onAt k i := if i < r then a.onAt k i else light d h (k+(r+d-1-i))
  inside i lt := by
    split
    · next hi => have := a.inside i hi;omega
    · split <;> omega
  forward i _ := by
    split
    · next hi => exact a.forward i hi
    · split <;> omega
  inj i li j lj e := by
    by_cases hi : i < r
    · have vi := a.inside i hi
      by_cases hj : j < r
      · rw [if_pos hi, if_pos hj] at e
        exact a.inj i hi j hj e
      rw [if_pos hi, if_neg hj] at e
      split at e <;> omega
    rw [if_neg hi] at e
    by_cases hj : j < r
    · have vj := a.inside j hj
      rw [if_pos hj] at e
      split at e <;> omega
    rw [if_neg hj] at e
    split at e <;> split at e <;> omega
  advance k i li := by
    by_cases hi : i < r
    · rw [if_pos hi,if_pos (a.inside i hi),if_pos hi]
      exact a.advance _ _ hi
    rw [if_neg hi,if_neg hi]
    by_cases last : i+1=r+d
    · rw [if_pos last,if_neg (lt_irrefl _),show r+d-1-i=0 by omega,
        show k+1+(r+d-1-r)=k+d by omega,Nat.add_zero]
      simp [light]
    rw [if_neg last,if_neg (by omega : ¬i+1<r),show k+1+(r+d-1-(i+1))=k+(r+d-1-i) by omega]
  count := by
    refine Eq.trans ?_ (add_count a hp hl)
    apply congrArg Finset.card
    ext i
    simp only [mem_filter]
  long i hi := by
    rcases mem_insert.mp hi with e | old
    · omega
    exact a.long _ old
  known i lt := by
    by_cases hi : i < r
    · rw [if_pos hi]
      exact fun b => mem_insert_of_mem (a.known i hi b)
    rw [if_neg hi]
    split
    · intro
      exact mem_insert.mpr (.inl (by omega))
    · intro;omega
  mark e he := by
    rcases mem_insert.mp he with eq | old
    · subst e
      refine ⟨r+d-1,by omega,?_,?_,?_⟩
      · rw [if_neg (by omega : ¬ r+d-1 < r),if_pos (by omega : r+d-1+1=r+d)]
        omega
      · intro j hj q
        by_cases l : j < r
        · rw [if_pos l] at q
          have := a.known j l (by omega)
          rw [q] at this
          exact False.elim (new this)
        rw [if_neg l] at q
        split at q <;> omega
      · intro n
        simp only [if_neg (by omega : ¬ r+d-1 < r),Nat.sub_self,Nat.add_zero]
        exact fall hp hl
    · obtain ⟨i,hi,eq,one,edge⟩ := a.mark _ old
      have b := a.long e old
      refine ⟨i,by omega,?_,?_,?_⟩
      · rw [if_pos hi];exact eq
      · intro j hj x
        by_cases l : j < r
        · rw [if_pos l] at x;exact one _ l x
        have ne : e ≠ d := fun h => new (h ▸ old)
        rw [if_neg l] at x
        split at x <;> omega
      · intro k;rw [if_pos hi,if_pos hi];exact edge k

end Plan
end
end Mex
