import Six

/-! At 58, cutting the first tail edge together with any two of the
six spokes leaves a four-spoke star and a 57-edge path of equal value. -/
namespace StarKayles
open Board

set_option maxHeartbeats 0

theorem no_tail_cut : ∀ i : Fin 58,
    (value 6 i.val ^^^ value 0 (57-i.val)) ≠ 0 ∧
    (i.val≤56 → (value 6 i.val ^^^ value 0 (56-i.val)) ≠ 0) := by
  decide +kernel

theorem must_detach {r : Nat}  :
    (value r 0 ^^^ value 0 57)=0 ↔ r=4 := by
  rw [plain,show value 0 57=4 by decide]
  constructor
  · intro e
    have v := congrArg (fun z => z ^^^ 4) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using v
  · intro e
    rw [e,Nat.xor_self]

theorem only_move (ok : Correct value 7) (b : Board) :
    (Move (star 6 58) b ∧ Loss b) ↔ b=pair (star 4 0) (star 0 57) := by
  constructor
  · rintro ⟨turn,lost⟩
    have v := (zero_iff ok (turn.stays (show Small 7 (star 6 58) from .inl (by decide)))).mp lost
    cases turn with
    | @spokes _ _ r hr =>
      rw [solve ok] at lost
      unfold exception at lost
      omega
    | @detach _ _ r j hr e =>
      have t : j=57 := by omega
      subst j
      have d := must_detach.mp v
      rw [d]
    | @cut _ _ i j d hd e =>
      have test := no_tail_cut ⟨i,by omega⟩
      simp only [score] at v
      rcases hd with rfl|rfl
      · rw [show j=57-i by omega] at v
        exact False.elim (test.1 v)
      · rw [show j=56-i by omega] at v
        exact False.elim (test.2 (by change i≤56; omega) v)
  · rintro rfl
    exact ⟨.detach (by decide) rfl,(zero_iff ok (by simp [Small])).mpr (by decide)⟩

/-- Distinguish the six spokes by their numbers 0 to 5 and the first
tail edge by 6. A center move is a nonzero seven-bit mask. -/
def choicesAtCenter :=
  ((List.range 128).filter fun m => m≠0).filter fun m =>
    m.testBit 6 && (((List.range 6).filter fun i => m.testBit i).length == 2)

theorem fifteen : choicesAtCenter.length=15 := by decide +kernel

/-- A path with n edges has n-1 pairs of consecutive edges. There
are also n-1 individual tail edges away from the center. -/
def totalMoves (s n : Nat) := if n=0 then 2^s-1 else (2^(s+1)-1) + (n-1) + (n-1)
theorem count : totalMoves 6 58=241 := by decide

end StarKayles
