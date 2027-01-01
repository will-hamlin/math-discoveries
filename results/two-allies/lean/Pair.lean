import Bounds

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

def Pair (p i j z : Int) := z%p = i ∨ z%p = j

variable {p i k : Int}

theorem distinct_mod (l : u < v) (h : v < u+p) : u%p ≠ v%p := by
  intro e
  have q := Int.sub_emod v u p
  rw [e,Int.sub_self,Int.zero_emod,Int.emod_eq_of_lt (by omega) (by omega)] at q
  omega

theorem sparse (a : Pair p i j s) (b : Pair p i j u) (c : Pair p i j v)
    (x : s < u) (y : u < v) : s+p ≤ v := by
  by_cases z : s+p ≤ v
  · exact z
  have e := distinct_mod (p := p) x (by omega)
  have f := distinct_mod (p := p) y (by omega)
  have g := distinct_mod (p := p) (u := s) (v := v) (by omega) (by omega)
  unfold Pair at *
  grind

theorem cut (h : 6 ≤ p) (a : Pair p i j (s-2)) (b : Pair p i j (s-1)) :
    Gap (Pair p i j) s (p-2) := by
  intro w l u v
  have := sparse a b v (by omega) (by omega)
  omega

theorem adjacent (h : 6 ≤ p) (a : Pair p i j u) (b : Pair p i j (u+1)) :
    Apart (Pair p i j) 2 := by
  intro x m n
  have e := distinct_mod (u := u) (v := u+1) (p := p) (by omega) (by omega)
  have f := distinct_mod (u := x) (v := x+2) (p := p) (by omega) (by omega)
  have z : (x%p+2)%p=(x+2)%p := by rw [Int.emod_add_emod]
  have g₁ := distinct_mod (u := u+1) (v := u+2) (p := p) (by omega) (by omega)
  have g₂ := distinct_mod (u := u) (v := (u+1)+2) (p := p) (by omega) (by omega)
  have t : x%p=u%p ∧ (x+2)%p=(u+1)%p ∨ x%p=(u+1)%p ∧ (x+2)%p=u%p := by
    unfold Pair at *
    grind
  rcases t with t|t
  · rw [t.1,Int.emod_add_emod,t.2] at z;exact g₁ z.symm
  · rw [t.1,Int.emod_add_emod,t.2] at z;exact g₂ z.symm

theorem shifted (z : Int) (e : Pair p i j (s+z)) : Pair p i j (s%p+z) := by
  unfold Pair at *
  rwa [Int.emod_add_emod]

theorem later_gap (g : Gap (Pair p i j) s u) : Gap (Pair p i j) (s+p) u := by
  intro z l b a
  apply g (z-p) (by omega) (by omega)
  unfold Pair at *
  rw [Int.sub_emod_right]
  exact a

end Longest.Rules
