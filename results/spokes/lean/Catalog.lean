import Middle
import Subsets

/-! Numbering the physical winning moves. Width-one cuts starting at
the center are counted only by the detach constructor. -/
namespace Spokes.Star
open StarKayles
open Board

inductive Cut
  | left (bs : List Bool)
  | right (bs : List Bool)
  | detach (bs : List Bool)
  | tail (i d : Nat)

def GoodCut (s : Nat) : Cut → Prop
  | .left bs => bs.length=s ∧ 0<removed bs ∧
      Loss (pair (star (s-removed bs) 5) (star s 0))
  | .right bs => bs.length=s ∧ 0<removed bs ∧
      Loss (pair (star s 5) (star (s-removed bs) 0))
  | .detach bs => bs.length=s ∧
      Loss (pair (pair (star (s-removed bs) 0) (star 0 4)) (star s 0))
  | .tail i d => (d=1 ∨ d=2) ∧ i+d≤5 ∧ (i≠0 ∨ d≠1) ∧
      Loss (pair (pair (star s i) (star 0 (5-i-d))) (star s 0))

def part (P : Prop) [Decidable P] (m : List Cut) : List Cut := if P then m else []

theorem part_mem {P : Prop} [Decidable P] {m : List Cut} {x : Cut} :
    x ∈ part P m ↔ P ∧ x ∈ m := by
  by_cases h : P <;> simp [part,h]

def onlySpokes (s : Nat) :=
  part (0<take s) ((labels s (take s)).map Cut.left)
def withTail (s : Nat) :=
  part (s%2=1) ((labels s 1).map Cut.detach)
def along (s : Nat) :=
  part (s%4=1) [.tail 1 1] ++ part (s%4≤1) [.tail 2 1] ++ part (s=1) [.tail 3 2]

def winning (s : Nat) := (onlySpokes s ++ withTail s) ++ along s

theorem catalogue (s : Nat) (c : Cut) : c ∈ winning s ↔ GoodCut s c := by
  cases c with
  | left bs =>
    simp [winning,onlySpokes,withTail,along,part_mem,what,GoodCut]
    have := removed_le bs
    constructor
    · rintro ⟨l,e,r⟩
      exact ⟨e,by omega,(spokes_win (by omega : s-removed bs<s)).mpr (by omega)⟩
    · rintro ⟨e,l,w⟩
      have := (spokes_win (by omega : s-removed bs<s)).mp w
      omega
  | right bs =>
    simp [winning,onlySpokes,withTail,along,part_mem,GoodCut]
    have := removed_le bs
    intro e l
    exact right_never (by omega)
  | detach bs =>
    simp [winning,onlySpokes,withTail,along,part_mem,what,GoodCut]
    have := removed_le bs
    rw [detach_win (by omega : s-removed bs≤s)]
    omega
  | tail i d =>
    simp [winning,onlySpokes,withTail,along,part_mem,GoodCut]
    constructor
    · intro u
      have t : d=1 ∨ d=2 := by omega
      have e : i+(5-i-d)+d=5 := by omega
      refine ⟨t,by omega,by omega,(tail_win s t e).mpr ?_⟩
      unfold chain_win; omega
    · rintro ⟨t,l,_,v⟩
      have e := (tail_win s t (by omega : i+(5-i-d)+d=5)).mp v
      unfold chain_win at e
      omega

theorem part_nodup (P : Prop) [Decidable P] {m : List Cut} (h : m.Nodup) :
    (part P m).Nodup := by by_cases e : P <;> simp [part,e,h]

theorem once (s : Nat) : (winning s).Nodup := by
  have x : (onlySpokes s).Nodup :=
    part_nodup _ (distinct_map Cut.left (by simp) (distinct_labels _ _))
  have y : (withTail s).Nodup :=
    part_nodup _ (distinct_map Cut.detach (by simp) (distinct_labels _ _))
  have u : (along s).Nodup := by
    unfold along part
    repeat' first | split | (solve | simp)
  rw [winning,List.nodup_append,List.nodup_append]
  refine ⟨⟨x,y,?_⟩,u,?_⟩
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (part_mem.mp ha).2
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (part_mem.mp hb).2
    simp
  · intro a ha b hb
    simp only [onlySpokes,withTail,List.mem_append,part_mem,List.mem_map] at ha
    simp only [along,List.mem_append,part_mem,List.mem_singleton] at hb
    rcases ha with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩ <;>
      rcases hb with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> simp

end Spokes.Star
