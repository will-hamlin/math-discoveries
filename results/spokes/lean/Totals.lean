import Catalog

namespace Spokes.Star

def tally (s : Nat) :=
  ((if 0<take s then choose s (take s) else 0) + (if s%2=1 then s else 0)) +
    ((if s%4=1 then 1 else 0) + (if s%4≤1 then 1 else 0) + (if s=1 then 1 else 0))

theorem part_len (P : Prop) [Decidable P] (l : List Cut) :
    (part P l).length = if P then l.length else 0 := by
  by_cases e : P <;> simp [part,e]

theorem count_all (s : Nat) : (winning s).length=tally s := by
  simp only [winning,onlySpokes,withTail,along,List.length_append,part_len,
    List.length_map,how_many,one,List.length_cons,List.length_nil,tally]

theorem small_count : ∀ s : Fin 13, 0<s.val → (tally s.val=1 ↔ s.val=12) := by
  decide +kernel

theorem only_twelve {s : Nat} (h : 0<s) : (winning s).length=1 ↔ s=12 := by
  rw [count_all]
  by_cases a : s<13
  · exact small_count ⟨s,a⟩ h
  · by_cases b : s%2=1
    · rw [tally,if_pos b]
      omega
    · by_cases c : s%4=0
      · have f : take s=5 := by unfold take; repeat' first | omega | split
        have m := more (s:=s) (d:=5) (by decide) (by omega)
        rw [tally,f,if_pos (by decide : 0<5)]
        omega
      · have f : take s=0 := by unfold take; repeat' first | omega | split
        have u : tally s=0 := by rw [tally,f]; repeat' first | omega | split
        omega

/-- All nonempty subsets at each center, plus four other single edges
and the four consecutive pairs along the path. -/
def legal_count (s : Nat) := (2^s-1)+(2^(s+1)-1)+4+4

theorem three_sizes :
    legal_count 12=12294 ∧ (winning 8).length=71 ∧ (winning 12).length=1 ∧
      (winning 16).length=4369 := by
  simp only [count_all]
  decide +kernel

end Spokes.Star
