import Offsets
import Blocks

/-! The proposed function F satisfies the actual colored-row recursion. -/
namespace BluePins
open StarKayles

theorem advance {n : Nat} (h : n<240 ∨ grows n) :
    Mex (Cuts blue F n) (16*(n/240)+base (n%240)) := by
  have m := base_mex (r:=n%240) (by omega)
  constructor
  · intro cut
    rcases (split_at _ _).mp cut with a|a
    · have := earlier_lt a
      omega
    · obtain ⟨v,e,eq⟩ := a
      exact m.1 (by rwa [←show v=base (n%240) by omega])
  · intro z hz
    apply (split_at _ _).mpr
    by_cases low : z<16*(n/240)
    · left
      have g : grows n := h.resolve_left (by omega)
      have b : hole n=16 := by simp [hole,g]
      exact ⟨z/16,z%16,by omega,far.2 _ (by omega),by omega⟩
    · exact .inr ⟨z-16*(n/240),m.2 _ (by omega),by omega⟩

theorem constant {n : Nat} (h : ¬(n<240 ∨ grows n)) :
    Mex (Cuts blue F n) (hole n) := by
  have e := fixed n (fun g => h (.inr g))
  have f : 240≤n := by omega
  constructor
  · intro cut
    rcases (split_at _ _).mp cut with a|a
    · obtain ⟨c,v,_,u,w⟩ := a
      exact far.1 (by rwa [←show v=hole n by omega])
    · have := here_ge a
      omega
  · intro z hz
    exact (split_at _ _).mpr (.inl ⟨0,z,by omega,far.2 _ hz,by omega⟩)

theorem colored (n : Nat) : Mex (Cuts blue F n) (F n) := by
  by_cases h : n<240 ∨ grows n
  · exact (show 16*(n/240)+base (n%240) = F n by rw [F,if_pos h]) ▸ advance h
  · exact (show hole n = F n by rw [F,if_neg h]) ▸ constant h

end BluePins
