import Pair

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}
variable {p i z : Int}

theorem missing_three (no : ¬∃ v, 0 ≤ v ∧ v ≤ 6 ∧ Gap owns v 3)
    (l : 0 ≤ s) (u : s ≤ 6) : ∃ w, s ≤ w ∧ w < s+3 ∧ owns w := by
  by_cases a : ∃ w, s ≤ w ∧ w < s+3 ∧ owns w
  · exact a
  exact False.elim (no ⟨s,l,u,fun w e f h => a ⟨w,e,f,h⟩⟩)

theorem separated_schedule (h : 6 ≤ p) :
    (∃ v, 0 ≤ v ∧ v ≤ 6 ∧ Gap (Pair p i j) v 3) ∨
    (∃ v, 0 ≤ v ∧ v ≤ 3 ∧ Gap (Pair p i j) v 2 ∧ Gap (Pair p i j) (v+3) 2) := by
  by_cases yes : ∃ v, 0 ≤ v ∧ v ≤ 6 ∧ Gap (Pair p i j) v 3
  · exact Or.inl yes
  obtain ⟨e,l,u,q⟩ := missing_three yes (s := 0) (by decide) (by decide)
  obtain ⟨f,m,v,t⟩ := missing_three yes (s := e+1) (by omega) (by omega)
  obtain ⟨g,n,w,r⟩ := missing_three yes (s := f+1) (by omega) (by omega)
  have eq := sparse q t r (by omega) (by omega)
  right
  refine ⟨e+1,by omega,by omega,?_,?_⟩
  · intro o lo hi x
    have := sparse q x t (by omega) (by omega)
    omega
  · intro o lo hi x
    have := sparse t x r (by omega) (by omega)
    omega

theorem consecutive_schedule (h : 6 ≤ p) (v₁ : Pair p i j u) (v₂ : Pair p i j (u+1)) :
    ∃ s, 0 ≤ s ∧ s < p ∧ Gap (Pair p i j) s (p-2) ∧
      (8 ≤ s → Gap (Pair p i j) 0 6) := by
  let w := (u+2)%p
  have a : Pair p i j (w-2) := by
    unfold w
    change Pair p i j ((u+2)%p+(-2))
    exact shifted (-2) (by rwa [show u+2+(-2)=u by omega])
  have b : Pair p i j (w-1) := by
    unfold w
    change Pair p i j ((u+2)%p+(-1))
    exact shifted (-1) (by rwa [show u+2+(-1)=u+1 by omega])
  have l : 0 ≤ w := Int.emod_nonneg _ (by omega)
  have n : w < p := Int.emod_lt_of_pos _ (by omega)
  refine ⟨w,l,n,cut h a b,?_⟩
  intro k
  have e : Pair p i j ((w-p)-2) := by
    rw [show w-p-2=w-2-p by omega]
    unfold Pair at a ⊢
    rwa [Int.sub_emod_right]
  have f : Pair p i j ((w-p)-1) := by
    rw [show w-p-1=w-1-p by omega]
    unfold Pair at b ⊢
    rwa [Int.sub_emod_right]
  exact (cut h e f).subset (by omega) (by omega)

theorem start_later (c : r.c = 1) (u : r.Team owns (start z.toNat) 0)
    (l : 0 ≤ s) (a : 0 ≤ m) (units : 2*s + m ≤ z) :
    ∃ w, r.Team owns w s ∧ Good w ∧ m ≤ w 0 := by
  have f : Good (start z.toNat) := by intro n;unfold start dot;grind
  have h := r.rates
  have k : r.base=2 := by omega
  have stock : (start z.toNat) 0 = z := by simp [start,dot];omega
  obtain ⟨w,t₁,x₁,n,_⟩ := follow_int l u f (by rw [stock,k];omega)
  rw [stock,k] at n
  rw [Int.zero_add] at t₁
  exact ⟨w,t₁,x₁,by omega⟩

end Longest.Rules
