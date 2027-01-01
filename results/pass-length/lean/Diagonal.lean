import CheckTable
namespace Pass.Nim
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem edge_check : rows.all (fun x => (List.range 6).all (fun i =>
    decide (mass x≤4 → tab x 6 (i+6)=tab x 4 (i+4)+4)))=true := by decide +kernel

theorem edge (x : Piles) (h : mass x≤4) (q : Nat) (l : 4≤q) : Diag x 4 q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases b : q≤9
    · have e := List.all_eq_true.mp edge_check x (small h)
      have k := of_decide_eq_true (List.all_eq_true.mp e (q-4) (List.mem_range.mpr (by omega))) h
      rw [show q-4+6=q+2 by omega,show q-4+4=q by omega] at k
      change face x 6 (q+2)=face x 4 q+4
      rw [checked x 6 _ (small h) (by decide) (by omega),
          checked x 4 _ (small h) (by decide) (by omega)]
      exact k
    · have r : face x 6 q=face x 4 (q-2)+4 := by
        have g := ih (q-2) (by omega) (by omega)
        unfold Diag at g; rw [show q-2+2=q by omega] at g
        exact g
      have f (p : Nat) (a : Nat) (n : p+mass x≤a) :
          face x p (a+2)=face x p a+2 :=
        nim.period (pile p x) a (show mass (pile p x)≤a by rw [mass_pile];exact n)
      have u := f 4 (q-2) (by omega)
      rw [show q-2+2=q by omega] at u
      change face x 6 (q+2)=face x 4 q+4
      rw [f 6 q (by omega),r,u]

theorem diagonal (x : Piles) (h : mass x≤4) (p q : Nat) (l : 4≤p) (r : 4≤q) :
    face x (p+2) (q+2)=face x p q+4 := by
  induction eq : mass x+p+q using Nat.strongRecOn generalizing x p q with
  | ind k ih =>
    by_cases e : p=4
    · subst p; exact edge x h q r
    by_cases f : q=4
    · subst q; rw [mirror x (p+2),mirror x p]; exact edge x h p l
    apply diagonal_step x p q (by omega) (by omega)
    intro z m
    obtain ⟨w,_,_,a,b,t⟩ := below m
    exact ih (mass z.1+z.2.1+z.2.2) (by omega) z.1 (by omega) z.2.1 z.2.2
      (by omega) (by omega) rfl

end Pass.Nim
