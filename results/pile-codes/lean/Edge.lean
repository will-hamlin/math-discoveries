import Pair
import Parity

/-! A sharp change occurs one step short of the long-pile range. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

theorem one_of_absent (o : 0<odds x) (p : ∀ y, Step x y → g y≠1) : g x=1 := by
  have a := upper p
  have b := zero x
  omega

/-- One positive odd pile beats a shorter even pile. Zero piles may remain. -/
theorem alone (l : live x=1) (o : odds x=1) (e : n%2=0) (u : n<x.sum) :
    g (n::x)=1 := by
  induction n using Nat.strongRecOn generalizing x with
  | ind m ih =>
    refine one_of_absent (by rw [odds]; omega) ?_
    intro w p
    cases p with
    | head =>
      rename_i k
      cases k with
      | zero => omega
      | succ r =>
        have t := ih r (by omega) l o (by omega) (by omega)
        have d := straight x r
        omega
    | tail t =>
      have d := down t
      have s := stats t
      have a := counts x
      rename_i y
      have b := counts y
      have f := (zero (m::y)).mpr (by rw [odds]; omega)
      omega
    | both t =>
      rename_i y k
      have d := down t
      have s := stats t
      have a := counts x
      have b := counts y
      obtain ⟨z,r,i,j⟩ := select_step y 0 1 (by omega) (by omega) (by omega)
      have c := stats r
      have v := counts z
      cases k with
      | zero => omega
      | succ q =>
        have f := ih q (by omega) (x:=z) (by omega) (by omega) (by omega) (by omega)
        have w := diff (Step.both (n:=q) r)
        omega

theorem separated (a : x.sum≤n) (e : n%2=0) : g (n::x)≠1 := by
  have d := halve x n a
  have b := zero x
  have c := zero (n::x)
  rw [odds] at c
  omega

theorem adjust (h : x.sum>0) (o : odds x=0 ∨ odds x=2) :
    ∃ y, Step x y ∧ y.sum+1=x.sum ∧ odds y=1 := by
  have l := counts x
  rcases o with u|u
  · obtain ⟨y,p,t,v⟩ := select_step x 0 1 (by omega) (by omega) (by omega)
    exact ⟨_,p,by omega,by omega⟩
  · obtain ⟨y,p,t,v⟩ := select_step x 1 0 (by omega) (by omega) (by omega)
    exact ⟨_,p,by omega,by omega⟩

theorem changes (p : Step x y) : x.sum≤y.sum+odds x+odds y := by
  induction p <;> simp only [List.sum_cons,odds] <;> omega

/-- No separation assumption on the prefix. One odd pile suffices. -/
theorem one_short (o : odds x=1) (h : n+1=x.sum) : g (n::x)=1 := by
  induction e : x.sum using Nat.strongRecOn generalizing x n with
  | ind l ih =>
    have c := counts x
    refine one_of_absent (by rw [odds]; omega) ?_
    intro w p
    cases p with
    | tail t =>
      have u := down t
      exact separated (by omega) (by omega)
    | head =>
      rename_i m
      cases m with
      | zero => omega
      | succ b =>
        by_cases j : live x=1
        · have a := alone (n:=b) j o (by omega) (by omega)
          have d := straight x b
          omega
        obtain ⟨z,t,a,f⟩ := select_step x 1 1 (by omega) (by omega) (by omega)
        have r := ih z.sum (by omega) (x:=z) (n:=b) (by omega) (by omega) rfl
        have d := diff (Step.both (n:=b) t)
        omega
    | both t =>
      rename_i y m
      have u := down t
      have s := stats t
      have v := counts y
      by_cases a : y.sum≤m
      · have r := halve y m a
        intro f
        have w := (zero y).mp (by omega)
        have q := changes t
        omega
      cases m with
      | zero => omega
      | succ b =>
        obtain ⟨z,r,i,j⟩ := adjust (x:=y) (by omega) (by omega)
        have f := ih z.sum (by omega) (x:=z) (n:=b) j (by omega) rfl
        have d := diff (Step.both (n:=b) r)
        omega

/-- This pins down which member of the pair comes first. -/
theorem at_sum (o : odds x=1) : g (x.sum::x)=2*g x := by
  have a := halve x x.sum (Nat.le_refl _)
  have b := counts x
  have c := zero x
  have d : g (x.sum::x)≤2*g x := by
    apply upper
    intro w p e
    generalize v : x.sum = n at p
    cases p with
    | head =>
      have k := one_short o v.symm
      omega
    | tail t =>
      have f := down t
      have m := diff t
      have q := halve _ x.sum (Nat.le_of_lt f)
      rw [v] at q
      omega
    | both t =>
      have f := down t
      have m := diff t
      have q := halve _ (x.sum-1) (Nat.le_sub_one_of_lt f)
      rw [v, Nat.add_sub_cancel] at q
      omega
  omega

theorem exact_tail (o : odds x=1) (h : x.sum≤n) :
    g (n::x)=2*g x+(n-x.sum)%2 := phase (at_sum o) h

end
end PileCodes
