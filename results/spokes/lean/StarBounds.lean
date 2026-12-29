import Grundy
import Checks
import Packing

/-! Fixed tail length n, growing spoke count s. Independently check
only the ordinary path through length 167. -/
namespace Spokes.Star
open StarKayles
set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_row 0 through 167 as ordinary167

theorem path : Correct value 0 := by
  have rep : ∀ r, r≤0 → Repeat value r 71 12 := by
    intro r h
    have : r=0 := by omega
    subst r
    exact path_period
  apply StarKayles.lift (by decide : 0<12) plain rep path_period
  intro s hs n hn bound
  have : s=0 := by omega
  subst s
  exact passed hn (run_ok ordinary167 _ hn bound)

theorem kayles (n : Nat) : grundy 0 n≤8 := by
  rw [table_unique path (by decide)]
  exact path_bound n

theorem mex (s n : Nat) : Mex (accepts grundy s n) (grundy s n) :=
  actual s _ _ (.inl (Nat.le_refl _))

theorem size {k : Nat} {a : Board} (h : Small k a) : score grundy a ≤ edges a := by
  induction e : edges a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases l : score grundy a≤n
    · exact l
    obtain ⟨b,t,r⟩ := (rated (actual k) h).2 n (by omega)
    have u := t.fewer
    have := ih _ (e ▸ u) (t.stays h) rfl
    omega

theorem top (s n : Nat) : grundy s n≤s+n :=
  size (a:=.star s n) (k:=s) (.inl (Nat.le_refl _))

theorem div_xor (a j : Nat) :
    (a ^^^ grundy 0 j)/16=a/16 := by
  have e := @Nat.xor_div_two_pow a (grundy 0 j) 4
  change (a ^^^ grundy 0 j)/16=a/16 ^^^ (grundy 0 j)/16 at e
  have := kayles j
  rw [e,Nat.div_eq_of_lt (by omega : grundy 0 j<16),Nat.xor_zero]

theorem add_xor (a p j : Nat) :
    ((a+16*p) ^^^ grundy 0 j) = (a ^^^ grundy 0 j)+16*p := by
  have u := div_xor a j
  have v := div_xor (a+16*p) j
  have r (x : Nat) : (x ^^^ grundy 0 j)%16=x%16 ^^^ grundy 0 j%16 :=
    @Nat.xor_mod_two_pow x (grundy 0 j) 4
  have w := r (a+16*p)
  rw [show (a+16*p)%16=a%16 by omega,←r] at w
  omega

theorem small_xor : ∀ a : Fin 16, ∀ b : Fin 9,
    a.val ^^^ b.val ≤ a.val+8 := by decide +kernel

theorem xor_bound (a j : Nat) : a ^^^ grundy 0 j ≤ a+8 := by
  have m := kayles j
  have u := small_xor ⟨a%16,by omega⟩ ⟨grundy 0 j,by omega⟩
  change a%16 ^^^ grundy 0 j ≤ a%16+8 at u
  have e := add_xor (a%16) (a/16) j
  rw [show a%16+16*(a/16)=a by omega] at e
  omega

theorem center_miss (s j : Nat) : s<grundy s (j+1) ^^^ grundy 0 j := by
  apply Nat.lt_of_not_ge
  intro h
  apply (mex s (j+1)).1
  refine .inr (.inl ⟨_,j,h,rfl,?_⟩)
  rw [grundy_center,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem bottom (s n : Nat) : s≤grundy s n+7 := by
  cases n with
  | zero => rw [grundy_center]; omega
  | succ j =>
    have := center_miss s j
    have := xor_bound (grundy s (j+1)) j
    omega

theorem band {a s : Nat} (h : 16*a≤s) (n : Nat) : 16*a≤grundy s n := by
  cases n with
  | zero => rwa [grundy_center]
  | succ j =>
    have := center_miss s j
    have := div_xor (grundy s (j+1)) j
    omega

end Spokes.Star
