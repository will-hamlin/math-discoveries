import Winner

/-! All sufficiently long losing games require exactly six spokes.
Length 58 prevents moving the cutoff down even by one. -/
namespace StarKayles
open Board

theorem long_tail (ok : Correct value 7) (s n : Nat) (hn : 59≤n) :
    Loss (star s n) ↔ s=6 ∧ n%12=10 := by
  rw [solve ok]
  unfold exception
  omega

theorem unique_spokes {s t n : Nat} (u : Loss (star s n)) (v : Loss (star t n)) :
    s=t := by
  have lo : ¬s<t := fun h => (Loss.eq_def _ ▸ v : ∀ b, Move (star t n) b → ¬Loss b)
    _ (.spokes h) u
  have hi : ¬t<s := fun h => (Loss.eq_def _ ▸ u : ∀ b, Move (star s n) b → ¬Loss b)
    _ (.spokes h) v
  omega

theorem infinite (ok : Correct value 7) (s : Nat) :
    (∀ b, ∃ n, b≤n ∧ Loss (star s n)) ↔ s=6 := by
  constructor
  · intro h
    obtain ⟨n,u,v⟩ := h 59
    exact ((long_tail ok s n u).mp v).1
  · intro h b
    exact ⟨70+12*b,by omega,(long_tail ok _ _ (by omega)).mpr ⟨h,by omega⟩⟩

theorem exact_six (ok : Correct value 7) {a p : Nat} (hp : 0<p) :
    (∀ n, a≤n → (Loss (star 6 (n+p)) ↔ Loss (star 6 n))) ↔ 59≤a ∧ p%12=0 := by
  constructor
  · intro h
    have v := h (70+12*a) (by omega)
    rw [long_tail ok _ _ (by omega),long_tail ok _ _ (by omega)] at v
    have r : p%12=0 := by omega
    by_cases c : 59≤a
    · exact ⟨c,r⟩
    · have e := h 58 (by omega)
      rw [long_tail ok _ _ (by omega),solve ok] at e
      unfold exception at e
      omega
  · rintro ⟨u,v⟩ n hn
    rw [long_tail ok _ _ (by omega),long_tail ok _ _ (by omega)]
    omega

theorem puzzle (ok : Correct value 7) :
    Loss (star 6 34) ∧ Loss (star 6 46) ∧ ¬Loss (star 6 58) ∧
    ∀ k, Loss (star 6 (70+12*k)) := by
  refine ⟨(solve ok _ _).mpr (by decide),(solve ok _ _).mpr (by decide),
    fun h => (by decide : ¬exception 6 58) ((solve ok _ _).mp h),?_⟩
  intro k
  exact (long_tail ok _ _ (by omega)).mpr ⟨rfl,by omega⟩

end StarKayles
