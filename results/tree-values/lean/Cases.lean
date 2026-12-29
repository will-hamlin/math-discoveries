import Branches

/-! Which small opening values can occur with fewer than two direct
leaves? Write t for the count of one-tip branches. -/
namespace StoneValues.Trees
open Classical Graph Node Small
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {k : Nat}

theorem named_value (a : (link l w).value=k) {z : Nat} (u : z<k) :
    (link l w).Starts z := (opening _).2 _ (by omega)

theorem no_sun_tip (positive : ∀ i, 0<w i) (i : Fin n) (j : Fin (w i)) :
    (link 0 w).score (single (tip i j))=0 := by
  rw [only_at (y:=branch i) (by simp) (fun v => tip_link v i j)]
  let p := take (single (tip i j : Node 0 w)) (single (branch i))
  have m : (link 0 w).Move p (sweep 0 w i) := by
    refine ⟨?_,?_,?_⟩
    · rintro v (e|e)
      · exact .inr (.inr ⟨j,e⟩)
      · exact .inr (.inl e)
    · intro h
      have a : p hub := h.symm ▸ (show sweep 0 w i hub from .inl rfl)
      simp [p,take,single] at a
    · intro v y d
      refine ⟨d,branch i,.inr rfl,?_⟩
      apply ((simple 0 w).2 _ _).mp
      apply (fork_link v i).mpr
      rcases y with v|e|f
      · exact .inl v
      · exact (d (.inr e)).elim
      · exact .inr f
  have z := (sweep_low 0 positive i (by decide : 0≤2)).mpr (by simp [low])
  rw [if_neg (show (link 0 w).score p≠0 from fun h => changes m (z.trans h.symm))]

theorem sun_needed (positive : ∀ i, 0<w i) (v : (link l w).value=k)
    (u : 2≤k) : 0<l := by
  by_cases d : l=0
  · subst l
    obtain ⟨x,r⟩ := named_value v (by omega : 1<k)
    cases x with
    | hub => simpa [low] using (hub_codes 0 w positive (by decide : 1≤2)).mp r
    | sun i => exact Fin.elim0 i
    | branch i =>
      have t := no_direct w i positive
      unfold headValue at t
      have := positive i
      omega
    | tip i j => rw [no_sun_tip positive] at r; omega
  · omega

theorem even_small (positive : ∀ i, 0<w i) (h : times w 1%2=0) :
    (link 1 w).value≤2 := by
  apply Nat.le_of_not_gt
  intro bad
  have a := (opening _).2 2 bad
  have m := (hub_codes 1 w positive (by decide : 1≤2)).mpr (by simp [low,h])
  obtain ⟨i,_,e⟩ := big_opening (by decide : 2≤2) a (by omega)
  change headValue 1 w i=2 at e
  by_cases f : w i=1
  · have j : 0<times w 1 := pos.mpr ⟨i,f⟩
    have z := head_one positive i (by unfold restCount; rw [if_pos f]; omega) f
    omega
  · have z := skip_one positive i (by unfold restCount; rw [if_neg f]; exact h)
    have := positive i
    omega

theorem one_even (positive : ∀ i, 0<w i) (h : times w 1=1) (b : times w 2%2=0) :
    (link 1 w).value≤2 := by
  apply Nat.le_of_not_gt
  intro bad
  have m : (link 1 w).score (single hub)≠2 := by
    rw [Ne,hub_codes 1 w positive (by decide : 2≤2)]
    unfold low
    omega
  obtain ⟨i,_,e⟩ := big_opening (by decide : 2≤2) ((opening _).2 2 bad) m
  change headValue 1 w i=2 at e
  have t := heads 1 w i
  have := positive i
  have f : w i=1 ∨ w i=2 := by omega
  rcases f with u|u
  · have z := head_above_two positive i (by simp [restCount,u,h])
      (by simp [restCount,u,b]) u
    omega
  · have j : 0<times w 2 := pos.mpr ⟨i,u⟩
    have z := skip_two positive i (by omega) (by simp [restCount,u,h])
      (.inr (by unfold restCount; rw [if_pos u]; omega))
    omega

theorem one_odd (positive : ∀ i, 0<w i) (h : times w 1=1) (b : times w 2%2=1) :
    (link 1 w).value≤3 := by
  apply Nat.le_of_not_gt
  intro bad
  have m := (hub_codes 1 w positive (by decide : 2≤2)).mpr (by unfold low; omega)
  obtain ⟨i,_,e⟩ := big_opening (by decide : 2≤3) ((opening _).2 3 bad) (by omega)
  change headValue 1 w i=3 at e
  have t := heads 1 w i
  have := positive i
  have f : w i=1 ∨ w i=2 ∨ w i=3 := by omega
  rcases f with u|u|u
  · have z := head_two positive i (by simp [restCount,u,h])
      (.inr (by simp [restCount,u,b])) u
    omega
  · have z := two_forced positive i (by simp [restCount,u,h])
      (by unfold restCount; rw [if_pos u]; omega) (by omega)
    omega
  · have z := skip_two positive i (by omega) (by simp [restCount,u,h])
      (.inr (by simp [restCount,u,b]))
    omega

theorem narrow (positive : ∀ i, 0<w i) (v : (link 1 w).value=k)
    (u : 4≤k) : 3≤times w 1 ∧ (link 1 w).score (single hub)=2 ∧
      ∀ i, w i=1 → headValue 1 w i=2 := by
  have odd : times w 1%2=1 := by
    by_cases b : times w 1%2=0
    · have := even_small positive b; omega
    · omega
  have many : 3≤times w 1 := by
    by_cases c : times w 1=1
    · by_cases b : times w 2%2=0
      · have := one_even positive c b; omega
      · have := one_odd positive c (by omega); omega
    · omega
  refine ⟨many,?_,?_⟩
  · exact (hub_codes 1 w positive (by decide : 2≤2)).mpr (by unfold low; omega)
  · intro i h
    apply head_two positive i _ _ h
    · unfold restCount; rw [if_pos h]; omega
    · left; unfold restCount; rw [if_pos h]; omega

end
end StoneValues.Trees
