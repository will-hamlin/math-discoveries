import Solution

/-! From a specified seat of a specified room, all other rooms form
one gap. The labels are tracked in order all the way around the ring. -/
namespace Rings
open Rooms Classical
noncomputable section

variable {n m : Nat}

def turn (v : Fin n) (i : Nat) : Fin n :=
  ⟨(v.val+i)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

def ring (n : Nat) : Graph n :=
  fun v w => v ≠ w ∧ (turn v 1 = w ∨ turn w 1 = v)

@[simp] theorem turn_zero (v : Fin n) : turn v 0 = v :=
  Fin.ext (by simp [turn,Nat.mod_eq_of_lt v.isLt])

@[simp] theorem turn_all (v : Fin n) : turn v n = v :=
  Fin.ext (by simp [turn,Nat.mod_eq_of_lt v.isLt])

theorem turn_add (v : Fin n) (i j : Nat) : turn (turn v i) j = turn v (i+j) := by
  apply Fin.ext
  simp [turn,Nat.mod_add_mod,Nat.add_assoc]

theorem next_inj {v w : Fin n} (h : turn v 1 = turn w 1) : v = w := by
  have e := congrArg (fun u => turn u (n-1)) h
  have x : 1+(n-1)=n := by have := v.isLt; omega
  simpa only [turn_add,x,turn_all] using e

theorem turn_val (v : Fin n) {i : Nat} (h : i ≤ n) :
    (turn v i).val = if v.val+i < n then v.val+i else v.val+i-n := by
  change (v.val+i)%n = _
  split
  next h' => exact Nat.mod_eq_of_lt h'
  next h' =>
    have := v.isLt
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ v.val+i),Nat.mod_eq_of_lt (by omega)]

theorem turn_once (v : Fin n) (i j : Nat) (lo : 0 < i) (hi : i < n)
    (hj : j ≤ n) (e : turn v i = turn v j) : i=j := by
  have eq := congrArg Fin.val e
  rw [turn_val v (Nat.le_of_lt hi),turn_val v hj] at eq
  split at eq <;> split at eq <;> omega

theorem ring_arc (v : Fin n) : Arc (ring n) (turn v) (n-1) := by
  have hn := v.isLt
  constructor
  · intro i j hi hd hj e
    exact turn_once v i j hi (by omega) (by omega) e
  · intro i hi hd w
    have ne (j : Nat) (hj : j ≤ n) (d : i ≠ j) : turn v i ≠ turn v j :=
      fun e => d (turn_once v i j hi (by omega) hj e)
    have prev : turn (turn v (i-1)) 1 = turn v i := by
      rw [turn_add,show i-1+1=i by omega]
    constructor
    · rintro ⟨_,h|h⟩
      · right
        rw [←h,turn_add]
      · exact Or.inl (next_inj (h.trans prev.symm))
    · rintro (rfl|rfl)
      · exact ⟨ne _ (by omega) (by omega),Or.inr prev⟩
      · exact ⟨ne _ (by omega) (by omega),Or.inl (turn_add ..)⟩

theorem turn_reaches (v w : Fin n) (ne : v ≠ w) :
    Hole (turn v) (n-1) w := by
  have neq : v.val ≠ w.val := fun h => ne (Fin.ext h)
  have := v.isLt
  have := w.isLt
  by_cases h : v.val < w.val
  · refine ⟨w.val-v.val,by omega,by omega,Fin.ext ?_⟩
    rw [turn_val v (by omega)]
    split <;> omega
  · refine ⟨n+w.val-v.val,by omega,by omega,Fin.ext ?_⟩
    rw [turn_val v (by omega)]
    split <;> omega

theorem ring_fits (v : Fin n) (i : Fin m) : Fits (turn v) (n-1) (start v i) := by
  intro w
  constructor
  · intro h
    apply turn_reaches
    rintro rfl
    exact (show start v i v ≠ empty from present.mpr ⟨i,rfl,rfl⟩) h
  · intro h
    have ne : w ≠ v := by
      intro e
      apply (ring_arc v).left
      rw [turn_zero]
      rwa [e] at h
    funext j
    simp [start,empty,ne]

def seedPair (i : Fin m) : Tip m := (fun j => j = i,fun j => j = i)

theorem opening (v : Fin n) (i : Fin m) :
    Losing (ring n) (start v i) ↔ EndLoss (n-1) True (seedPair i) := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have e : n-1+1=n := by have := v.isLt; omega
  have same : Same (turn v) (n-1) := by simp [Same,e]
  have solid : Solid (turn v) (n-1) (start v i) := by
    intro w hw hl _
    rw [turn_zero] at hl
    exact False.elim (hw (turn_reaches v w (Ne.symm hl)))
  have tips_eq : tips (turn v) (n-1) (start v i) = seedPair i := by
    simp [tips,e,seedPair]
    funext j
    simp [start]
  rw [solution hm (ring_arc v) (ring_fits v i),Label,tips_eq,propext (iff_true_intro same)]
  exact and_iff_right solid

theorem first_iff (hn : 0 < n) : First (ring n) m ↔
    ∃ i : Fin m, EndLoss (n-1) True (seedPair i) := by
  constructor
  · rintro ⟨v,i,h⟩
    exact ⟨i,(opening v i).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨0,hn⟩,i,(opening _ _).mpr h⟩

theorem pure_period (hm : 0 < m) :
    ∃ k, 0 < k ∧ ∀ n, 0 < n → (First (ring (n+k)) m ↔ First (ring n) m) := by
  obtain ⟨k,hk,h⟩ := periodic hm
  refine ⟨k,hk,?_⟩
  intro n hn
  rw [first_iff (by omega),first_iff hn,show n+k-1=k+(n-1) by omega]
  simp only [h]

inductive Reached (n m : Nat) : State n m → Prop
  | initial (v : Fin n) (i : Fin m) : Reached n m (start v i)
  | play {s t : State n m} : Reached n m s → Move (ring n) s t → Reached n m t

theorem arc_exists {s : State n m} (h : Reached n m s) :
    ∃ d z, Arc (ring n) z d ∧ Fits z d s := by
  induction h with
  | initial v i => exact ⟨_,_,ring_arc v,ring_fits v i⟩
  | play _ g ih =>
    obtain ⟨_,_,a,h⟩ := ih
    obtain ⟨_,_,_,ar,f⟩ := next_gap a h g.2
    exact ⟨_,_,ar,f⟩

end
end Rings
