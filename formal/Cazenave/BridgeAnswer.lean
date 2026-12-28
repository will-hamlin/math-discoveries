import Cazenave.BridgeGraph
import Cazenave.TestPlane
import Cazenave.Bridge

/-! Turn the arithmetic on a two-dimensional plane into a graph counterexample. -/
namespace BridgeRadius
open SimpleGraph Finset RandicGap RandicGap.Removal Real
open scoped Classical
noncomputable section

variable {n : ℕ}

def scale : Role n → ℝ
  | none => 27
  | some none => 28
  | some (some _) => 29

def signal (a b : ℝ) (v : Vertex n) : ℝ :=
  (if v.1 then b else a) * scale v.2

theorem norm_signal (n : ℕ) (a b : ℝ) :
    ∑ v : Vertex n, signal a b v ^ 2 = normSq (n+2:ℝ) a b := by
  simp [signal,scale,Fintype.sum_prod_type,Fintype.sum_option,normSq]
  ring

private theorem rest (i : Fin n) (z : ℝ) :
    ∑ j : Fin n, (if i = j then 0 else z) = ((n:ℝ)-1)*z := by
  calc
    _ = ∑ j : Fin n, (z - if i = j then z else 0) := by
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j <;> simp [h]
    _ = _ := by simp [sum_sub_distrib]; ring

private def output (a b : ℝ) (v : Vertex n) : ℝ :=
  let x := if v.1 then b else a
  let y := if v.1 then a else b
  match v.2 with
  | none => n*(x*29)+y*27
  | some none => n*(x*29)
  | some (some _) => x*27+x*28+((n:ℝ)-1)*(x*29)

theorem row_signal (a b : ℝ) (v : Vertex n) :
    row (graph n) univ (signal a b) v = output a b v := by
  rw [row_full]
  rcases v with ⟨(_|_),(_|(_|i))⟩ <;>
    simp [Fintype.sum_prod_type,Fintype.sum_option,graph,ordinary,
      signal,scale,output,ite_not,rest] <;> ring

theorem energy_signal (n : ℕ) (a b : ℝ) :
    form (graph n) univ (signal a b) (signal a b) = energy (n+2:ℝ) a b := by
  unfold form
  simp_rw [row_signal]
  simp [Fintype.sum_prod_type,Fintype.sum_option,signal,scale,output,energy]
  ring

theorem variational (n : ℕ) :
    ∃ a b : ℝ, 0 < a^2+b^2 ∧
      energy (n+2:ℝ) a b ≤ second (graph n) * normSq (n+2:ℝ) a b := by
  obtain ⟨a,b,hp,h⟩ := test_plane (graph n) (signal 1 0) (signal 0 1)
  have lin : a • (signal 1 0 : Vertex n → ℝ) + b • signal 0 1 = signal a b := by
    ext v
    by_cases hv : v.1 = true <;> simp [signal,hv]
  rw [lin,norm_signal,energy_signal] at h
  exact ⟨a,b,hp,h⟩

theorem family (n : ℕ) (hn : 27 ≤ n) : BridgeQuestion.Breaks (n+2) (graph n) := by
  obtain ⟨hc,hr,hd⟩ := metric (show 0 < n by omega)
  refine ⟨order n,hc,hr,hd,?_⟩
  rw [hr,ENat.toNat_ofNat]
  norm_num
  have h := index_upper (graph n)
  rw [order] at h
  push_cast at h
  exact strict_of_variation (k:=n+2) (by exact_mod_cast (show 29 ≤ n+2 by omega))
    (by linarith) (variational n)

theorem answered : BridgeQuestion.Goal := by
  intro k hk
  let n := k-2
  have eq : k = n+2 := by omega
  refine ⟨Vertex n,inferInstance,inferInstance,inferInstance,graph n,inferInstance,?_⟩
  exact eq.symm ▸ family n (by omega)

#print axioms norm_signal
#print axioms row_signal
#print axioms energy_signal
#print axioms variational
#print axioms family
#print axioms answered
end
end BridgeRadius
