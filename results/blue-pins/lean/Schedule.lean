import Colored

/-! Exact losing positions after 67, a mixed arithmetic progression
after 107, and a pure progression at the multiples of 120. -/
namespace BluePins
open StarKayles

theorem blocks (m : Nat) : F (120*m)=8*m := by
  have g : grows (120*m) := by unfold grows; omega
  rw [F,if_pos (.inr g)]
  rcases (show (120*m)%240=0 ∨ (120*m)%240=120 by omega) with a|a
  · rw [a,show base 0=0 by decide]
    omega
  · rw [a,show base 120=8 by decide]
    omega

theorem large (b : Nat) : ∃ n, b<F n := by
  exact ⟨120*(b+1),by rw [blocks]; omega⟩

theorem nonperiodic {a p : Nat} (hp : 0<p) :
    ¬(∀ n, a≤n → F (n+p)=F n) := no_period large hp

theorem initial_losses : ∀ r : Fin 240, 68≤r.val → (F r.val=0 ↔ r.val%6=1) :=
  by decide +kernel

theorem loss {n : Nat} (h : 68≤n) : F n=0 ↔ n%6=1 := by
  by_cases a : n<240
  · exact initial_losses ⟨n,a⟩ h
  · by_cases g : grows n
    · rw [F,if_pos (.inr g)]
      unfold grows at g
      omega
    · rw [F,if_neg (fun e => e.elim a g : ¬(n<240 ∨ grows n)),hole,if_neg g]
      split <;> omega

theorem outcomes {a p : Nat} (hp : 0<p) :
    (∀ n, a≤n → (F (n+p)=0 ↔ F n=0)) ↔ 68≤a ∧ p%6=0 := by
  constructor
  · intro rep
    have t := rep (6*a+73) (by omega)
    rw [loss (by omega),loss (by omega)] at t
    have q : p%6=0 := by omega
    refine ⟨?_,q⟩
    by_cases good : 68≤a
    · exact good
    · have u := (rep 67 (by omega)).mp ((loss (by omega)).mpr (by omega))
      exact False.elim ((by decide : F 67≠0) u)
  · rintro ⟨x,y⟩ n e
    rw [loss (by omega),loss (by omega)]
    omega

theorem base_step : ∀ r : Fin 120, grows r.val →
    base (120+r.val)=base r.val+8 := by decide +kernel

theorem arithmetic {n : Nat} (g : grows n) : F (n+120)=F n+8 := by
  have g' : grows (n+120) := by unfold grows at *; omega
  rw [F,if_pos (.inr g'),F,if_pos (.inr g)]
  have t := base_step ⟨n%120,by omega⟩ (by change grows (n%120); unfold grows at *; omega)
  change base (120+n%120)=base (n%120)+8 at t
  rcases (show n%240=n%120 ∨ n%240=120+n%120 by omega) with a|a
  · rw [a,show (n+120)%240=120+n%120 by omega,t]
    omega
  · rw [a,show (n+120)%240=n%120 by omega,t]
    omega

theorem steady_check : ∀ r : Fin 240, 108≤r.val → ¬grows r.val →
    F r.val=hole r.val := by decide +kernel

theorem steady {n : Nat} (h : 108≤n) (g : ¬grows n) : F n=hole n := by
  by_cases a : n<240
  · exact steady_check ⟨n,a⟩ h g
  · rw [F,if_neg (fun e => e.elim a g : ¬(n<240 ∨ grows n))]

theorem schedule {a : Nat} :
    (∀ n, a≤n → F (n+120)=F n + (if grows n then 8 else 0)) ↔ 108≤a := by
  constructor
  · intro h
    by_cases e : 108≤a
    · exact e
    · have u := h 107 (by omega)
      exact False.elim ((by decide : F (107+120) ≠ F 107+(if grows 107 then 8 else 0)) u)
  · intro h n a
    by_cases g : grows n
    · rw [if_pos g,arithmetic g]
    · have g' : ¬grows (n+120) := by unfold grows at *; omega
      rw [if_neg g,Nat.add_zero,steady (by omega) g,steady (by omega) g']
      simp only [Nat.add_zero,hole,if_neg g,if_neg g',show (n+120)%6=n%6 by omega]

end BluePins
