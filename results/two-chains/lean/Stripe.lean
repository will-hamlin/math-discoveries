import Pattern

/-! A test for another Grundy value. The smaller values are already known. -/
namespace TwoChains
noncomputable section
variable {M m n k : ℕ} {R : Cross}

theorem stripe {m n : ℕ} (f : ℕ → ℕ) (L : ℕ → ℕ → Prop)
    (lower : ∀ {a b}, Agrees R M a → (grundy R a b < k ↔ L a b))
    (disjoint : ∀ a, ¬ L a (f a))
    (different : ∀ {i a}, i < a → f i ≠ f a)
    (earlier : ∀ {a b}, b < f a → ¬ L a b → ∃ i < a, ¬wall M i b ∧ b = f i)
    (h : Agrees R M m) : grundy R m n = k ↔ n = f m := by
  by_cases e : n = f m
  · refine iff_of_true ?_ e
    have lo : ¬ grundy R m n < k := fun u => disjoint m (e ▸ (lower h).mp u)
    by_contra bad
    obtain ⟨u,v,(⟨l,_,ev⟩|⟨l,eu⟩),g⟩ := smaller (show k < grundy R m n by omega)
    · subst v
      have eq := (stripe f L lower disjoint different earlier (h.before l)).mp g
      exact different l (eq.symm.trans e)
    · subst u
      have eq := (stripe f L lower disjoint different earlier h).mp g
      omega
  refine iff_of_false (fun g => no_same (R := R) (m := m) (n := n) ?_) e
  rw [g]
  rcases lt_or_gt_of_ne e with l | l
  · have z : ¬ L m n := fun u => by have := (lower h).mpr u; omega
    obtain ⟨i,im,a,f'⟩ := earlier l z
    exact ⟨i,n,.inl ⟨im,mt (h _ im _).mp a,rfl⟩,
      (stripe f L lower disjoint different earlier (h.before im)).mpr f'⟩
  · exact ⟨m,f m,.inr ⟨l,rfl⟩,(stripe f L lower disjoint different earlier h).mpr rfl⟩
termination_by m+n
decreasing_by all_goals omega

end
end TwoChains
