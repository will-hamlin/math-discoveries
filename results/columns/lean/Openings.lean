import Invariant

/-! Recover the complete set of winning starts in every length. -/
namespace Chain

def blanks (n : Nat) := List.replicate n (0 : Nat)
def single (x r y : Nat) := blanks x ++ 2^r :: blanks y

/-- First player wins from the empty strip. x and y count blank columns
before and after the single opening stone in row r. -/
def First (g : Graph) (n : Nat) : Prop :=
  ∃ x r y, x+1+y = n ∧ r < g.length ∧ Losing g (single x r y)

theorem single_along {g : Graph} (x r y : Nat) (hr : r < g.length) :
    Along g (size g) (single x r y) := by
  have blank (n : Nat) (p : Nat) (h : p ≠ size g) : Along g p (blanks n) := by
    induction n generalizing p with
    | zero => exact h
    | succ n ih =>
      refine ⟨size_pos g,Or.inr (Or.inl rfl),ih _ ?_⟩
      simp [phase,h,Ne.symm (size_ne g)]
  have h : 2^r < size g := Nat.pow_lt_pow_right (by decide) hr
  induction x with
  | zero =>
    refine ⟨h,Or.inl rfl,blank _ _ ?_⟩
    rw [phase,if_neg (by have := Nat.two_pow_pos r; omega)]
    omega
  | succ x ih =>
    refine ⟨size_pos g,Or.inl rfl,?_⟩
    rw [show phase g (size g) 0 = size g by simp [phase]]
    exact ih

inductive Reach (g : Graph) : List Nat → Prop
  | start {x r y} : r < g.length → Reach g (single x r y)
  | later {xs ys} : Reach g xs → Move g xs ys → Reach g ys

theorem Reach.interval {g : Graph} {xs : List Nat} (h : Reach g xs) :
    Along g (size g) xs := by
  induction h with
  | start hr => exact single_along _ _ _ hr
  | later _ hm ih => exact ih.grow hm.1

def drift (a : Machine) (i n : Nat) := a.read i (blanks n)

theorem drift_add (a : Machine) (i m n : Nat) :
    drift a i (m+n) = drift a (drift a i m) n := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change drift a (a.go i 0) (m+n) = drift a (drift a (a.go i 0) m) n
    exact ih _

theorem read_single (a : Machine) (i x r y : Nat) :
    a.read i (single x r y) = drift a (a.go (drift a i x) (2^r)) y := by
  induction x generalizing i with
  | zero => rfl
  | succ x ih => exact ih (a.go i 0)

theorem read_right (a : Machine) (i x r y : Nat) :
    a.read i (single x r (y+1)) = a.go (a.read i (single x r y)) 0 := by
  rw [read_single,read_single,drift_add]
  rfl

/-- Track the run on blanks and every run with exactly one stone. -/
abbrev Frontier := Nat × List Nat

def extend (a : Machine) (s : Frontier) : Frontier :=
  (a.go s.1 0,(((List.range a.g.length).map fun r => a.go s.1 (2^r)) ++
    (s.2.map fun q => a.go q 0)).eraseDups)

def starts (a : Machine) : Nat → Frontier
  | 0 => (0,[])
  | n+1 => extend a (starts a n)

theorem starts_first (a : Machine) (n : Nat) :
    (starts a n).1 = drift a 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [starts,extend,drift_add]
    simp only [ih]
    rfl

theorem starts_other (a : Machine) (n j : Nat) :
    j ∈ (starts a n).2 ↔
      ∃ x r y, x+1+y = n ∧ r < a.g.length ∧ a.read 0 (single x r y) = j := by
  induction n generalizing j with
  | zero => simp [starts]
  | succ n ih =>
    simp only [starts,extend,List.mem_eraseDups,List.mem_append,List.mem_map,
      List.mem_range,starts_first]
    constructor
    · rintro (⟨r,hr,rfl⟩|⟨q,hq,rfl⟩)
      · exact ⟨n,r,0,rfl,hr,by rw [read_single]; rfl⟩
      · obtain ⟨x,r,y,h,hr,rfl⟩ := (ih q).mp hq
        exact ⟨x,r,y+1,by omega,hr,read_right ..⟩
    · rintro ⟨x,r,y,h,hr,rfl⟩
      cases y with
      | zero =>
        have he : x = n := by omega
        subst x
        exact Or.inl ⟨r,hr,by rw [read_single]; rfl⟩
      | succ y =>
        exact Or.inr ⟨_,(ih _).mpr ⟨x,r,y,by omega,hr,rfl⟩,(read_right ..).symm⟩

def existsStart (a : Machine) (n : Nat) : Bool := (starts a n).2.any a.fin

theorem first_iff {a : Machine} (k : Kernel a.g (a.yes 0)) (n : Nat) :
    First a.g n ↔ existsStart a n = true := by
  rw [existsStart,List.any_eq_true]
  constructor
  · rintro ⟨x,r,y,he,hr,h⟩
    exact ⟨_,(starts_other ..).mpr ⟨x,r,y,he,hr,rfl⟩,(k.correct (single_along x r y hr)).mp h⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨x,r,y,he,hr,rfl⟩ := (starts_other ..).mp hj
    exact ⟨x,r,y,he,hr,(k.correct (single_along x r y hr)).mpr h⟩

end Chain
