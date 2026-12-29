import Fixed

/-! Existence and uniqueness of the full family of star values. The
earlier periodic table needs no assumption about how the other rows
behave. -/
namespace StarKayles

theorem unique_mex {P : Nat → Prop} {x y : Nat} (u : Mex P x) (v : Mex P y) : x=y := by
  have a : ¬x<y := fun h => u.1 (v.2 _ h)
  have b : ¬y<x := fun h => v.1 (u.2 _ h)
  omega

theorem some_mex {P : Nat → Prop} {u : Nat} (miss : ¬P u) : ∃ x, Mex P x := by
  induction u using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ i, i<n → P i
    · exact ⟨n,miss,h⟩
    · apply Classical.byContradiction
      intro w
      exact h (fun i e => Classical.byContradiction (fun k => w (ih i e k)))

theorem exists_next (g : Row) (s n : Nat) (hn : 0<n) : ∃ x, Mex (accepts g s n) x := by
  let u := options g s n
  apply some_mex (u:=u)
  intro bad
  have v := (present hn g s u).mpr bad
  have t := Nat.testBit_lt_two_pow (Nat.lt_two_pow_self (n:=u))
  exact Bool.noConfusion (v.symm.trans t)

def history (a : Nat) (f : ∀ i j : Nat, i+j<a → Nat) : Row :=
  fun i j => if h : i+j<a then f i j h else 0

noncomputable def extend (s n : Nat) (f : ∀ i j : Nat, i+j<s+n → Nat) : Nat :=
  if hn : 0<n then Classical.choose (exists_next (history (s+n) f) s n hn)
  else s

noncomputable def grundy (s n : Nat) : Nat :=
  extend s n (fun i j _ => grundy i j)
termination_by s+n
decreasing_by assumption

theorem congr_choices {f g : Row} {s n : Nat}
    (same : ∀ i, i≤s → ∀ j, i+j<s+n → f i j=g i j) :
    accepts f s n = accepts g s n := by
  have one {f g : Row} (a : ∀ i, i≤s → ∀ j, i+j<s+n → f i j=g i j)
      (z) (h : accepts f s n z) : accepts g s n z := by
    rcases h with ⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩
    · exact .inl ⟨r,h,(a r (by omega) n (by omega)).symm.trans e⟩
    · rw [a r h 0 (by omega),a 0 (by omega) j (by omega)] at e
      exact .inr (.inl ⟨r,j,h,t,e⟩)
    · rw [a s (by omega) i (by omega),a 0 (by omega) j (by omega)] at e
      exact .inr (.inr ⟨i,j,d,h,t,e⟩)
  exact funext (fun z => propext ⟨one same z,one (fun i h j t => (same i h j t).symm) z⟩)

theorem grundy_center (s : Nat) : grundy s 0=s := by rw [grundy,extend]; simp

theorem actual (k : Nat) : Correct grundy k := by
  intro s n _
  by_cases h : 0<n
  · have E : accepts (history (s+n) (fun i j _ => grundy i j)) s n =
        accepts grundy s n := congr_choices (fun i _ j e => by simp [history,e])
    rw [←E]
    conv => rhs; rw [grundy,extend,dif_pos h]
    exact Classical.choose_spec _
  · have t : n=0 := by omega
    subst n
    exact center grundy_center s

theorem table_unique {g : Row} {k : Nat} (hc : Correct g k) {s : Nat} (hs : s≤k) (n : Nat) :
    grundy s n=g s n := by
  induction he : s+n using Nat.strongRecOn generalizing s n with
  | ind t ih =>
    have a : Mex (accepts grundy s n) (grundy s n) := actual k _ _ (.inl hs)
    have h : accepts grundy s n=accepts g s n := by
      apply congr_choices
      exact fun i e j u => ih (i+j) (by omega) (by omega : i≤k) j rfl
    rw [h] at a
    exact unique_mex a (hc _ _ (.inl hs))

theorem actual_loss (s n : Nat) : Loss (.star s n) ↔ grundy s n=0 :=
  zero_iff (actual s) (show Small s (.star s n) from .inl (Nat.le_refl _))

end StarKayles
