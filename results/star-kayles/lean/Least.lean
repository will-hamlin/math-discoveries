import Consequences

/-! The eight full-value rows used for the outcome proof each have
least eventual period 12. Their starting points differ. -/
namespace StarKayles

def onset : Nat → Nat
  | 0 => 71
  | 1 => 70
  | 2 => 152
  | 3 => 141
  | 4 => 142
  | 5 => 286
  | 6 => 286
  | _ => 215

set_option maxHeartbeats 0
theorem initial : ∀ s : Fin 8, ∀ i : Fin 286, onset s.val≤i.val →
    value s.val (i.val+12) = value s.val i.val := by decide +kernel

theorem before : ∀ s : Fin 8,
    value s.val (onset s.val-1) ≠ value s.val (onset s.val-1+12) := by decide +kernel

theorem distinct : ∀ s : Fin 8, ∀ r : Fin 12, r.val≠0 →
    ∃ i : Fin 12, value s.val (288+i.val) ≠ value s.val (288+i.val+r.val) := by
  decide +kernel

theorem begins {s : Nat} (hs : s≤7) : Repeat value s (onset s) 12 := by
  intro i hi
  by_cases h : i<286
  · exact initial ⟨s,by omega⟩ ⟨i,h⟩ hi
  · exact after s i (by omega)

theorem many {s : Nat} (hs : s≤7) {i : Nat} (hi : onset s≤i) (p : Nat) (hp : p%12=0) :
    value s (i+p)=value s i := by
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero hp
  clear hp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,begins hs (i+12*d) (by omega),ih]

theorem least {s a p : Nat} (hs : s≤7) (hp : 0<p) :
    Repeat value s a p ↔ onset s≤a ∧ p%12=0 := by
  constructor
  · intro h
    have bd : onset s≤286 := (by decide : ∀ t : Fin 8, onset t.val≤286) ⟨s,by omega⟩
    have u : p%12=0 := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨i,ne⟩ := distinct ⟨s,by omega⟩ ⟨p%12,by omega⟩ bad
      change value s (288+i.val) ≠ value s (288+i.val+p%12) at ne
      apply ne
      have l := many hs (i:=288+i.val) (by omega) (12*a) (by omega)
      have r := many hs (i:=288+i.val+p%12) (by omega) (12*a+p-p%12) (by omega)
      rw [←l,←r,show 288+i.val+p%12+(12*a+p-p%12)=288+i.val+12*a+p by omega]
      exact (h _ (by omega)).symm
    refine ⟨?_,u⟩
    apply Classical.byContradiction
    intro t
    have w := h (onset s-1) (by omega)
    have v := many hs (i:=onset s-1+12) (by omega) (p-12) (by omega)
    rw [show onset s-1+12+(p-12)=onset s-1+p by omega] at v
    exact before ⟨s,by omega⟩ (w.symm.trans v)
  · rintro ⟨l,r⟩ i hi
    exact many hs (by omega) p r

theorem least_full (ok : Correct value 7) {s a p : Nat} (hs : s≤7) (hp : 0<p) :
    Repeat grundy s a p ↔ onset s≤a ∧ p%12=0 := by
  rw [←least hs hp]
  simp only [Repeat,table_unique ok hs]

end StarKayles
