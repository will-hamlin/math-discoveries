import Puzzle
import Pattern

namespace CubeSix
open CubePack

theorem good_origin : Works (single 0) := by
  intro d hd
  have center : closed (single 0) = ball := ball_eq.symm
  rw [center] at hd ⊢
  obtain ⟨hin,hout⟩ := (has_and _ _ _).mp hd
  refine ((third_move ball ball_move).2 d ⟨?_,(has_near _ _).mp hin⟩).2
  have h := (has_not _ _).mp hout
  simpa [has] using h

theorem shape_sufficient {s : Board} (h : Shape s) : ¬Wins s := by
  obtain ⟨c,d,hd,rfl⟩ := h
  have hc := works_transport (originTo c) good_origin
  rw [all_origins c] at hc
  exact hc d hd

def Listed (k : Nat) : Prop := ∀ p ∈ choices k,
  (boundary (closed (single p.1))).getLsbD p.2.val = true ∧
    setup k ||| added k p = picture p.1 p.2

theorem via_table (k : Nat) (hc : spare (setup k) = 0) (ok : Listed k)
    (table : Answers (allowed k) (white (setup k))) : Necessary (setup k) := by
  intro t ht hl
  obtain ⟨m,hm,hmb,rfl⟩ := legal_decompose ht
  by_cases yes : m ∈ allowed k
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp yes
    exact ⟨_,_,(ok p hp).1,(ok p hp).2⟩
  rw [border_eq hc] at hmb
  obtain ⟨a,b⟩ := play rfl hc hmb
  have hs : spare (setup k ||| m) = 0 := Classical.byContradiction fun z => hl (win_spare _ z)
  obtain ⟨r,⟨hr,hrb,hrc⟩,cold⟩ := table m ⟨hm,hmb,b.symm.trans hs⟩
    (fun x hx e => yes (e.symm ▸ hx))
  obtain ⟨c,d⟩ := play a hs hrb
  rw [← a,← border_eq hs] at hrb
  exact (hl ((wins_iff _).mpr ⟨_,legal_add _ _ hrb hr,cold _ c (d.trans hrc)⟩)).elim

theorem case1 : Necessary (setup 1) :=
  via_table 1 (by decide +kernel) (by unfold Listed; decide +kernel) Strategy.case1
theorem case2 : Necessary (setup 2) :=
  via_table 2 (by decide +kernel) (by unfold Listed; decide +kernel) Strategy.case2
theorem case3 : Necessary (setup 3) :=
  via_table 3 (by decide +kernel) (by unfold Listed; decide +kernel) Strategy.case3
theorem case4 : Necessary (setup 4) :=
  via_table 4 (by decide +kernel) (by unfold Listed; decide +kernel) Strategy.case4
theorem case6 : Necessary ball :=
  via_table 6 (by decide +kernel) (by unfold Listed; decide +kernel) Strategy.case6

/-- Any spare overlooked on a turn is still a spare after that turn. -/
theorem forced {s t : Board} (ht : legal s t) (hl : ¬Wins t) : sub (spare s) t := by
  have hs := ((legal_sub _ _).mp ht).2.1
  have hw : sub (white t) (white s) := by
    intro i hi
    simp only [white,has_not,has_or] at hi ⊢
    exact fun e => hi (e.imp (hs i) (near_mono hs i))
  intro i hi
  obtain ⟨a,b⟩ := (has_and _ _ _).mp hi
  apply Classical.byContradiction
  intro h
  have key : has (spare t) i := (has_and _ _ _).mpr
    ⟨(has_and _ _ _).mpr ⟨near_mono hs i ((has_and _ _ _).mp a).1,(has_not _ _).mpr h⟩,
    (has_not _ _).mpr (fun e => (has_not _ _).mp b (near_mono hw i e))⟩
  exact hl (win_spare _ (fun e => has_zero i (e ▸ key)))

/-- The sixth neighbor must be taken. Taking just that neighbor hands
the opponent the puzzle, which has a winning move. -/
theorem case5 : Necessary (setup 5) := by
  intro t ht hl
  have h := (legal_sub _ _).mp ht
  have h5 : sub (setup 5) ball := by rw [sub_iff]; decide +kernel
  have hb : sub ball t := by
    rw [show ball = setup 5 ||| spare (setup 5) by decide +kernel]
    intro i hi
    exact ((has_or _ _ _).mp hi).elim (h.2.1 i) (forced ht hl i)
  have ne : ball ≠ t := by
    rintro rfl
    obtain ⟨a,b⟩ := (third_move ball ball_move).2 3 (legal_pair 3 (by decide))
    exact hl ((wins_iff _).mpr ⟨_,(legal_iff _ _).mp a,b⟩)
  refine case6 t ((legal_sub _ _).mpr ⟨ne,hb,?_⟩) hl
  intro i hi
  exact (has_or _ _ _).mpr (((has_or _ _ _).mp (h.2.2 i hi)).imp (h5 i) (near_mono h5 i))

theorem modeled {k : Nat} (lo : 0 < k) (hi : k ≤ 6) : Necessary (setup k) := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6

/-- Applying the indicated adjacent swaps takes any set of k axes to
the first k axes, while leaving zero fixed. -/
private def axes (i : Square) := (List.range 6).filter (fun a => i.val.testBit a)

private def pack (i : Square) : List Nat :=
  (axes i).zipIdx.flatMap fun (a,b) =>
    (List.range (a-b)).reverse.map (fun j => 6+b+j)

private def allUnits := [32,16,8,4,2,1]

private theorem route_correct : ∀ i : Square,
    let m := lane i.val (enum allUnits)
    let k := (axes i).length
    m = 0 ∨ (0 < k ∧ k ≤ 6 ∧ transport (pack i) (single 0 ||| m) = setup k) := by
  decide +kernel

theorem from_zero : FromFirst (single 0) := by
  intro s hs
  obtain ⟨m,hne,hm,rfl⟩ := legal_decompose hs
  rw [show boundary (single 0) = covers allUnits by decide +kernel] at hm
  obtain ⟨i,hi,he⟩ := enum_all _ _ hm
  let j : Square := ⟨i,hi⟩
  have r := route_correct j
  change lane j.val (enum allUnits) = m at he
  dsimp only at r
  rw [he] at r
  obtain ⟨a,b,h⟩ := r.resolve_left hne
  apply necessary_transport (pack j)
  rw [h]
  exact modeled a b

/-- For every legal opening and second move, precisely the moves making a ball
and one of its distance-two vertices are winning third moves. -/
theorem all_third_moves : Classification := by
  intro i s t hs ht
  have h := fromFirst_transport (originTo i) from_zero
  rw [all_origins] at h
  exact ⟨h s ((legal_iff _ _).mp hs) t ((legal_iff _ _).mp ht),shape_sufficient⟩

#print axioms all_third_moves

end CubeSix
