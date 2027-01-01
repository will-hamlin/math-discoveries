import Pairs

/-!
Every clean window of m² input periods certifies the entire future.
For a new pick, repeat its vacant slot and the last smaller marked slot
together. That forces the pick to have occurred already at this phase.
-/
namespace Mex.Stream
open scoped Classical
noncomputable section
variable {m p S t u : ℕ} (a : Stream m p)

theorem pick_le (phase : t % p = u % p) (h : ¬ a.bit u (a.pick t)) :
    a.pick u ≤ a.pick t := le_of_not_gt (fun lt => h (a.smaller _ _ phase.symm lt))

theorem pick_seen (g : a.good (fun v => S ≤ v ∧ v < t)) (w : a.witnessed S t) :
    ∃ u, (S ≤ u ∧ u < t) ∧ t % p = u % p ∧ a.pick u = a.pick t := by
  let P := fun v => (S ≤ v ∧ v < t) ∧ t % p = v % p
  have gp : a.good P := fun v hv z hz => g _ hv.1 _ hz.1
  have same : ∀ v, P v → ∀ z, P z → v % p = z % p :=
    fun _ hv _ hz => hv.2.symm.trans hz.2
  by_cases pos : 0 < a.pick t
  case neg =>
    obtain ⟨u,hu,ph,_,bk⟩ := w 0 (a.pick t)
    have le := a.pick_le ph (mt bk.mpr (a.vacant t))
    exact ⟨u,hu,ph,by omega⟩
  let F := a.marked P
  let y := Nat.findGreatest F (a.pick t-1)
  have hy : F y := Nat.findGreatest_spec (Nat.zero_le _) (.inl rfl)
  have yl : y ≤ a.pick t-1 := Nat.findGreatest_le _
  have lt : y < a.pick t := by omega
  have b : a.bit t y := by
    rcases hy with eq | eq | ⟨z,hz,ez⟩
    · rw [eq]; exact (a.zero _).mpr pos
    · have := a.cap t; omega
    · rw [← ez]
      exact a.smaller _ _ hz.2 (by omega)
  obtain ⟨u,hu,phase,byy,bk⟩ := w y (a.pick t)
  have pu : P u := ⟨hu,phase⟩
  have low := (a.prefix_on_marks gp same pu hy).mp (byy.mp b)
  have up := a.pick_le phase (mt bk.mpr (a.vacant t))
  refine ⟨u,hu,phase,?_⟩
  by_contra e
  have le : a.pick u ≤ y := Nat.le_findGreatest (show a.pick u ≤ a.pick t-1 by omega)
    (show F (a.pick u) from a.active_mark pu)
  omega

theorem extend (g : a.good (fun v => S ≤ v ∧ v < t)) (w : a.witnessed S t) :
    a.good (fun v => S ≤ v ∧ v < t+1) := by
  intro i hi j hj phase
  by_cases ei : i = t
  · subst i
    intro lt bt
    have v : j < t := lt_of_le_of_ne (Nat.le_of_lt_succ hj.2) (by rintro rfl;omega)
    obtain ⟨u,hu,ph,bk,bj⟩ := w (a.pick t) (a.pick j)
    have up := a.pick_le ph (mt bk.mpr (a.vacant t))
    exact g u hu j ⟨hj.1,v⟩ (ph.symm.trans phase) (by omega) (bj.mp bt)
  have hi' : S ≤ i ∧ i < t := ⟨hi.1,by have := hi.2;omega⟩
  by_cases ej : j = t
  · subst j
    obtain ⟨u,hu,ph,eq⟩ := a.pick_seen g w
    have h := g i hi' u hu (phase.trans ph)
    unfold clean at *
    rwa [eq] at h
  exact g i hi' j ⟨hj.1,by have := hj.2;omega⟩ phase

theorem forever (g : a.good (fun v => S ≤ v ∧ v < S+m*m*p)) :
    a.good (fun v => S ≤ v) := by
  have more : ∀ t ≥ S+m*m*p, a.good (fun v => S ≤ v ∧ v < t) := by
    intro t b
    induction t, b using Nat.le_induction with
    | base => exact g
    | succ n hn ih => exact a.extend ih (a.witness hn ih)
  intro i hi j hj
  exact more (S+m*m*p+i+j+1) (by omega) i ⟨hi,by omega⟩ j ⟨hj,by omega⟩

theorem repeat_picks {d : ℕ} (same : ∀ x, a.bit (S+d*p) x ↔ a.bit S x) :
    ∀ t, a.pick (S+t+d*p) = a.pick (S+t) := by
  have step : ∀ t, (∀ x, a.bit (S+t+d*p) x ↔ a.bit (S+t) x) →
      a.pick (S+t+d*p) = a.pick (S+t) := by
    intro t h
    have ph := phase_mul p (S+t) d
    exact le_antisymm (a.pick_le ph.symm (mt (h _).mp (a.vacant _)))
      (a.pick_le ph (mt (h _).mpr (a.vacant _)))
  intro t
  apply step
  induction t with
  | zero => exact same
  | succ n ih =>
    intro x
    rw [show S+(n+1)+d*p = S+n+d*p+1 by omega,← Nat.add_assoc S n 1,
      a.step,a.step,ih,step n ih]

/-- If the block permutation returns the state, it also returns the picks. -/
theorem returns (g : a.good (fun v => S ≤ v)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ t, a.pick (S+t+orderOf σ*p) = a.pick (S+t) := by
  obtain ⟨σ,hσ⟩ := a.block g S (fun _ => True)
    (fun i _ h _ => show S ≤ S+i*p+h by omega)
  let d := orderOf σ
  have same : ∀ x, a.bit (S+d*p) x ↔ a.bit S x := by
    intro x
    by_cases lt : x < m
    · have h := a.powers S d σ (fun i _ => hσ i trivial) 0 d (by omega) ⟨x,lt⟩
      simpa [d,pow_orderOf_eq_one] using h
    exact iff_of_false (fun h => lt (a.bound _ _ h)) (fun h => lt (a.bound _ _ h))
  exact ⟨σ,a.repeat_picks same⟩

theorem periodic :
    ∃ S ≤ m*m*m*(m*m*p), ∃ σ : Equiv.Perm (Fin m),
      ∀ t, a.pick (S+t+orderOf σ*p) = a.pick (S+t) := by
  obtain ⟨S,b,g⟩ := a.plateau (m*m)
  exact ⟨S,b,a.returns (a.forever g)⟩

end
end Mex.Stream
