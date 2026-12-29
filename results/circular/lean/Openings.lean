import Table
import Rotation

/-! Opening moves. The cut used by the solver can be put just to
the left of the opening stone. The other columns start out blank. -/
open Chain
namespace Circular

def atCut (r t : Nat) := (2^r)::List.replicate t 0

def single (l r t : Nat) := List.replicate l 0 ++ atCut r t

def First (n : Nat) :=
  ∃ l r t, r < 3 ∧ l+1+t=n ∧ Loss (single l r t)

def startRule (n r : Nat) : Prop :=
  if n < 20 then
    if r = 1 then n ∈ [2,5,9,11,14,16] else n ∈ [1,3,6,9,11,12,16]
  else n % 3 = (if r = 1 then 2 else 1)

instance (n r : Nat) : Decidable (startRule n r) := by
  unfold startRule
  split <;> try split
  all_goals infer_instance

def winRule (n : Nat) : Prop :=
  if n < 20 then n ∈ [1,2,3,5,6,9,11,12,14,16] else n % 3 ≠ 0

theorem blank_cuts (p t : Nat) : cuts p (List.replicate t 0) = 0 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,cuts,gap,ih]

theorem initial_ok {r : Nat} (hr : r < 3) (t : Nat) : Valid (atCut r t) := by
  have nz : 2^r ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have h : 2^r < 8 := by
    have x : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases x with rfl|rfl|rfl <;> decide
  refine ⟨nz,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact e.symm ▸ h
    · have t := (List.mem_replicate.mp e).2
      omega
  · simp only [atCut,cuts,blank_cuts,Nat.add_zero,gap]
    split <;> decide

theorem blank_join (l r : Nat) :
    List.replicate (l+r) 0 = (List.replicate l 0 ++ List.replicate r 0 : List Nat) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl

theorem move_cut (l r t : Nat) : Loss (single l r t) ↔ Loss (atCut r (l+t)) := by
  rw [single,loss_swap]
  simp [atCut,Nat.add_comm t l]

noncomputable def drift (i t : Nat) := Cylinder.read i (List.replicate t 0)

theorem through (i : Nat) (xs ys : List Nat) :
    Cylinder.read i (xs++ys) = Cylinder.read (Cylinder.read i xs) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem drift_add (i u v : Nat) : drift i (u+v) = drift (drift i u) v := by
  simp only [drift,blank_join,through]

theorem drift_three {i c : Nat} (h : drift i (c+3) = drift i c)
    (t : Nat) (ht : c ≤ t) : drift i (t+3) = drift i t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show c+d+3=c+3+d by omega,drift_add,h,←drift_add]

set_option maxHeartbeats 0 in
theorem starts_repeat : ∀ r : Fin 3,
    drift (Cylinder.go 0 (2^r.val)) (25+3) = drift (Cylinder.go 0 (2^r.val)) 25 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early : ∀ (r : Fin 3) (t : Fin 28),
    Cylinder.fin (drift (Cylinder.go 0 (2^r.val)) t.val) = true ↔
      startRule (t.val+1) r.val := by
  decide +kernel

theorem at_origin (k : Kernel (Cylinder.yes 0)) {r : Nat} (hr : r < 3) (t : Nat) :
    Loss (atCut r t) ↔ startRule (t+1) r := by
  rw [k.correct (initial_ok hr t)]
  change Cylinder.fin (drift (Cylinder.go 0 (2^r)) t) = true ↔ _
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 28
    · exact early ⟨r,hr⟩ ⟨t,h⟩
    obtain ⟨v,rfl⟩ : ∃ v, t = v+3 := ⟨t-3,by omega⟩
    rw [drift_three (starts_repeat ⟨r,hr⟩) v (by omega),ih v (by omega)]
    unfold startRule
    rw [if_neg (show ¬v+1<20 by omega),if_neg (show ¬v+3+1<20 by omega)]
    rw [show (v+3+1)%3=(v+1)%3 by omega]

theorem opening (k : Kernel (Cylinder.yes 0)) (l r t : Nat) (hr : r < 3) :
    Loss (single l r t) ↔ startRule (l+1+t) r := by
  rw [move_cut,at_origin k hr,show l+t+1=l+1+t by omega]

theorem any_row (n : Nat) : (∃ r, r < 3 ∧ startRule n r) ↔ winRule n := by
  by_cases h : n < 20
  · simp only [startRule,winRule,if_pos h]
    constructor
    · rintro ⟨r,hr,h⟩
      split at h <;> simp only [List.mem_cons,List.not_mem_nil] at * <;> grind
    · intro hg
      by_cases h1 : n ∈ [2,5,9,11,14,16]
      · exact ⟨1,by decide,by simpa using h1⟩
      · refine ⟨0,by decide,?_⟩
        simp at *
        grind
  · simp only [startRule,winRule,if_neg h]
    constructor
    · rintro ⟨_,_,h⟩
      split at h <;> omega
    · intro u
      by_cases e : n%3=2
      · exact ⟨1,by decide,e⟩
      · exact ⟨0,by decide,show n%3=1 by omega⟩

theorem winner (k : Kernel (Cylinder.yes 0)) {n : Nat} (hn : 0 < n) :
    First n ↔ winRule n := by
  rw [←any_row]
  constructor
  · rintro ⟨l,r,t,hr,rfl,v⟩
    exact ⟨r,hr,(opening k l r t hr).mp v⟩
  · rintro ⟨r,hr,h⟩
    refine ⟨0,r,n-1,hr,by omega,(opening k _ _ _ hr).mpr ?_⟩
    rwa [show 0+1+(n-1)=n by omega]

theorem exact_onset (k : Kernel (Cylinder.yes 0)) {p c : Nat} (hp : 0 < p)
    (hc : 0 < c) :
    (∀ n, c ≤ n → (First (n+p) ↔ First n)) ↔ 20 ≤ c ∧ p%3=0 := by
  constructor
  · intro h
    have z := h (3*c+21) (by omega)
    rw [winner k (by omega),winner k (by omega),winRule,winRule,
      if_neg (by omega),if_neg (by omega)] at z
    have t : p%3=0 := by omega
    refine ⟨?_,t⟩
    apply Nat.le_of_not_gt
    intro u
    have b := h 19 (by omega)
    rw [winner k (by omega),winner k (by omega),winRule,if_neg (by omega)] at b
    have e : ¬winRule 19 := by simp [winRule]
    exact e (b.mp (by omega))
  · rintro ⟨hc,hp⟩ n h
    rw [winner k (by omega),winner k (by omega),winRule,winRule,
      if_neg (by omega),if_neg (by omega)]
    omega

end Circular
