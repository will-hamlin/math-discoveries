import Result

/-! The position with zero and all six of its neighbors occupied.
There are fifteen possible single stones. They all win. Taking any
larger set at once gives the opponent a win. -/
namespace CubeSix
open CubePack

def answers : List Board := pairs.map fun i => ball ||| single i

theorem ball_move : Move (single 0) ball := by
  rw [legal_iff,legal_sub]
  simp only [sub_iff]
  decide +kernel

theorem legal_pair : ∀ i ∈ pairs, eligible ball i := by
  unfold eligible neighbours
  decide +kernel

theorem singletons (t : Board) : (Move ball t ∧ ¬Wins t) ↔ t ∈ answers := by
  constructor
  · rintro ⟨ht,hl⟩
    obtain ⟨m,hm,hmb,rfl⟩ := legal_decompose ((legal_iff _ _).mp ht)
    have hc : spare ball = 0 := by decide +kernel
    have hw : white ball = 0xfffefee8fee8e880 := by decide +kernel
    rw [border_eq hc,hw] at hmb
    obtain ⟨a,b⟩ := play hw hc hmb
    have hs : spare (ball ||| m) = 0 := Classical.byContradiction fun z => hl (win_spare _ z)
    apply Classical.byContradiction
    intro bad
    have avoid : ∀ i ∈ pairs, m ≠ single i := by
      rintro i hi rfl
      exact bad (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have hn : ∀ a ∈ allowed 6, m ≠ a := by
      rw [show allowed 6 = pairs.map single by decide +kernel]
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact avoid i hi
    obtain ⟨r,⟨hr,hrb,hrc⟩,cold⟩ := other_moves m ⟨hm,hmb,b.symm.trans hs⟩ hn
    obtain ⟨c,d⟩ := play a hs hrb
    rw [← a,← border_eq hs] at hrb
    exact hl ((wins_iff _).mpr ⟨_,legal_add _ _ hrb hr,cold _ c (d.trans hrc)⟩)
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (third_move ball ball_move).2 i (legal_pair i hi)

/-- A duplicate-free list of exactly the fifteen winning successor boards. -/
theorem exactly_fifteen : answers.length = 15 ∧ answers.Nodup ∧
    ∀ t, (Move ball t ∧ ¬Wins t) ↔ t ∈ answers :=
  ⟨by decide +kernel,by decide +kernel,singletons⟩

#print axioms exactly_fifteen

end CubeSix
