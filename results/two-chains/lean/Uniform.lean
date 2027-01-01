import Onset
import Mathlib.Computability.Halting

/-!
A primitive recursive family of order relations. No computable function of
the family index can bound the onset, even with period two supplied.
-/
namespace TwoChains
open Nat.Partrec (Code)
open Nat.Partrec.Code
open scoped Classical
noncomputable section

def test (a : Code × ℕ) : Bool := (evaln a.2 a.1 0).isSome
def stops (e : Code) (s : ℕ) := test (e,s) = true
def halts (e : Code) := (eval e 0).Dom

def instanceFor (e : Code) : Cross :=
  fun i j => stops e (i/4) ∧ ¬stops e ((j-1)/4)

theorem bounded : Primrec test :=
  Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem primitive_order : PrimrecPred
    (fun x : Code × ℕ × ℕ => instanceFor x.1 x.2.1 x.2.2) := by
  have a : PrimrecPred (fun x : Code × ℕ => stops x.1 x.2) :=
    Primrec.eq.comp bounded (Primrec.const true)
  have l : Primrec (fun x : Code × ℕ × ℕ => x.2.1 / 4) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4)
  have r : Primrec (fun x : Code × ℕ × ℕ => (x.2.2 - 1) / 4) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp
      (Primrec.snd.comp Primrec.snd) (Primrec.const 1)) (Primrec.const 4)
  exact (a.comp (Primrec.fst.pair l)).and (a.comp (Primrec.fst.pair r)).not

variable {e : Code} {s t : ℕ}

theorem stops_iff : stops e s ↔ ∃ x, x ∈ evaln s e 0 := by
  unfold stops test
  simp [Option.isSome_iff_exists,Option.mem_def]

theorem monotone_test (l : s ≤ t) (h : stops e s) : stops e t := by
  obtain ⟨x,h⟩ := stops_iff.mp h
  exact stops_iff.mpr ⟨x,evaln_mono l h⟩

theorem detectable (e : Code) : halts e ↔ ∃ s, stops e s := by
  rw [halts,Part.dom_iff_mem]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨s,hs⟩ := evaln_complete.mp h
    exact ⟨s,stops_iff.mpr ⟨x,hs⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨x,hx⟩ := stops_iff.mp h
    exact ⟨x,evaln_sound hx⟩

theorem yes (h : halts e) : ∃ t, 0 < t ∧ stops e t ∧ instanceFor e = wall (4*t) := by
  have ex := (detectable e).mp h
  let t := Nat.find ex
  have ok : stops e t := Nat.find_spec ex
  obtain ⟨x,hx⟩ := stops_iff.mp ok
  have pos : 0 < t := evaln_bound hx
  have eq (i : ℕ) : stops e i ↔ t ≤ i :=
    ⟨fun hi => Nat.find_min' ex hi,fun l => monotone_test l ok⟩
  refine ⟨t,pos,ok,?_⟩
  funext i j
  apply propext
  rw [instanceFor,wall,eq,eq]
  omega

theorem no (h : ¬halts e) : instanceFor e = separate := by
  funext i j
  apply propext
  exact iff_of_false (fun a => h ((detectable e).mpr ⟨_,a.1⟩)) (by simp [separate])

theorem promise (e : Code) :
    Valid (instanceFor e) ∧ Many (instanceFor e) 1 ∧ ∃ b, Repeats (instanceFor e) b 2 := by
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    rw [eq]
    have even : (4*t)%2=0 := by omega
    exact ⟨wall_valid _,wall_many even,4*t,
      (exact_onset even _ _).mpr ⟨by decide,le_rfl⟩⟩
  rw [no h]
  exact ⟨separate_valid,plain_many,0,(plain_period 0 2).mpr (by decide)⟩

theorem no_bound : ¬ ∃ B : Code → ℕ, Computable B ∧
    ∀ e, Onset (instanceFor e) (B e) := by
  rintro ⟨B,hB,ok⟩
  apply ComputablePred.halting_problem 0
  have htest : Computable (fun e : Code => test (e,B e)) :=
    bounded.to_comp.comp (Computable.id.pair hB)
  refine ComputablePred.computable_iff.mpr ⟨_,htest,?_⟩
  funext e
  apply propext
  change halts e ↔ stops e (B e)
  refine ⟨fun h => ?_,fun v => (detectable e).mpr ⟨_,v⟩⟩
  obtain ⟨t,_,tst,eq⟩ := yes h
  have a := ok e
  rw [eq,wall_onset (by omega)] at a
  exact monotone_test (by omega) tst

theorem shift_iff (e : Code) : ConstantShift (instanceFor e) ↔ halts e := by
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    rw [eq]
    exact iff_of_true ⟨4*t,(exact_onset (by omega) _ _).mpr ⟨by decide,le_rfl⟩⟩ h
  rw [no h]
  refine iff_of_false ?_ h
  rintro ⟨b,g⟩
  have := (plain_period b 1).mp g
  omega

theorem no_period_one :
    ¬ComputablePred (fun e : Code => ConstantShift (instanceFor e)) :=
  fun a => ComputablePred.halting_problem 0 (a.of_eq shift_iff)

theorem zero_iff (e : Code) : ¬ Many (instanceFor e) 0 ↔ halts e := by
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    rw [eq]
    exact iff_of_true (finite_zero _) h
  rw [no h]
  exact iff_of_false (not_not.mpr plain_zero_many) h

theorem no_zero_test :
    ¬ComputablePred (fun e : Code => Many (instanceFor e) 0) :=
  fun a => ComputablePred.halting_problem 0 (a.not.of_eq zero_iff)

end
end TwoChains
