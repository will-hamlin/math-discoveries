import Least

/-! The answer at any one index is uniformly primitive recursive.
Even confirming that the start is zero is not semidecidable. -/
namespace TwoChains
open Nat.Partrec (Code)
open scoped Classical
noncomputable section

def point (x : Code × ℕ) :=
  if stops x.1 (x.2 / 4) then (if x.2 % 4 < 2 then x.2+3 else x.2-1)
  else x.2+3-2*(x.2%4)

theorem primitive_point : Primrec point := by
  have atStage : PrimrecPred (fun x : Code × ℕ => stops x.1 (x.2 / 4)) :=
    Primrec.eq.comp (bounded.comp
      (Primrec.fst.pair (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))))
      (Primrec.const true)
  have r : Primrec (fun x : Code × ℕ => x.2 % 4) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 4)
  have a : Primrec (fun x : Code × ℕ => x.2 + 3) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 3)
  exact Primrec.ite atStage
    (Primrec.ite (Primrec.nat_lt.comp r (Primrec.const 2)) a
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    (Primrec.nat_sub.comp a (Primrec.nat_mul.comp (Primrec.const 2) r))

theorem point_spec (e : Code) (m n : ℕ) :
    grundy (instanceFor e) m n = 3 ↔ n = point (e,m) := by
  have testAt : stops e (m/4) ↔ instanceFor e m 0 := by
    have nz : ¬stops e 0 := by
      intro h
      obtain ⟨x,hx⟩ := stops_iff.mp h
      exact Nat.lt_irrefl 0 (Nat.Partrec.Code.evaln_bound hx)
    simp [instanceFor,nz]
  simp only [point]
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    rw [eq,wall] at testAt
    rw [eq,cut3 (by omega),threeAt]
    by_cases hm : m < 4*t
    · have u := mt testAt.mp (by omega)
      rw [if_pos hm,if_neg u]
    · have u := testAt.mpr (by omega)
      rw [if_neg hm,if_pos u]
  rw [no h] at testAt
  have hn := mt testAt.mp (by simp [separate])
  rw [no h,free3,if_neg hn]

theorem start_zero (e : Code) : Period3 (instanceFor e) 0 4 ↔ ¬ halts e := by
  by_cases h : halts e
  · obtain ⟨t,ht,_,eq⟩ := yes h
    rw [eq,cut_period3 (by omega)]
    exact iff_of_false (by omega) (not_not.mpr h)
  rw [no h,free_period3]
  exact iff_of_true (by decide) h

theorem no_certificate : ¬REPred (fun e : Code => Period3 (instanceFor e) 0 4) :=
  fun a => ComputablePred.halting_problem_not_re 0 (a.of_eq start_zero)

end
end TwoChains
