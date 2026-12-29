import Exchange
import Schedule

/-! A bounded periodic family of additional options can force unbounded
values in the presence of every ordinary asymmetric Kayles cut. -/
namespace BluePins
open StarKayles

theorem offer_blocks (m : Nat) : G (83+120*m) = 16+8*m := by
  have h : offer (83+120*m) := by unfold offer; omega
  rw [G,if_pos h,Nat.add_sub_cancel_left,blocks]

theorem all_win {n : Nat} (h : 0<n) : G n ≠ 0 := by
  unfold G
  split
  · omega
  · intro u
    have v := (zeros (s:=0) (by decide) n).mp u
    unfold exception at v
    omega

theorem trade_large (b : Nat) : ∃ n, b<G n :=
  ⟨83+120*b,by rw [offer_blocks]; omega⟩

theorem trade_nonperiodic {a p : Nat} (hp : 0<p) :
    ¬(∀ n, a≤n → G (n+p)=G n) := no_period trade_large hp

/-- The stronger claim fails even for a purely periodic option set. -/
theorem counterexample :
    ∃ (E : Nat → Nat → Prop) (x : Nat → Nat),
      (∀ n z, E (n+120) z ↔ E n z) ∧ (∀ n z, E n z → z<16) ∧
      (∀ n, Mex (fun z => E n z ∨ Cuts All x n z) (x n)) ∧
      (∀ n, 0<n → x n≠0) ∧ (∀ b, ∃ n, b<x n) ∧
      (∀ a p, 0<p → ¬(∀ n, a≤n → x (n+p)=x n)) := by
  refine ⟨extra,G,?_,fun _ _ h => h.2,traded,fun _ h => all_win h,trade_large,?_⟩
  · intro n z
    simp only [extra,offer_period]
  · exact fun _ _ h => trade_nonperiodic h

end BluePins
