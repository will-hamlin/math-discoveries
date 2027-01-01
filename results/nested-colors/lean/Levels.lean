import Nested

/-! Choose a nonempty initial block of the most restricted colors.
An initial block A and the remaining board B contribute
(mass A + value B) / (1 + cap A). Round down for lo and up for hi. -/
namespace Nested
set_option maxHeartbeats 1800000

def first (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let i := first f n; if f i<f (n+1) then n+1 else i

theorem best (f : Nat → Nat) (n : Nat) :
    first f n≤n ∧ ∀ i≤n, f i≤f (first f n) ∧ (i<first f n → f i<f (first f n)) := by
  induction n with
  | zero =>
    rw [first];refine ⟨by omega,?_⟩
    intro i h;rw [show i=0 by omega];omega
  | succ n ih =>
    rw [first]
    split
    · refine ⟨by omega,?_⟩
      intro i h
      by_cases t : i=n+1
      · subst i;omega
      · have := ih.2 i (by omega);omega
    · refine ⟨by omega,?_⟩
      intro i h
      by_cases t : i=n+1
      · subst i;omega
      · exact ih.2 i (by omega)

def maxVal (f : Nat → Nat) (n : Nat) := f (first f n)

def divide (up : Bool) (t d : Nat) :=
  (t + if up then d else 0)/(d+1)

def level (up : Bool) : Board → Nat
  | [] => 0
  | z::x => maxVal (fun i =>
      let a := z::x.take i
      divide up (mass a+level up (x.drop i)) (cap a)) x.length
termination_by x => x.length
decreasing_by simp;omega

def lo := level false
def hi := level true
def prediction (x : Board) := lo x+hi x

theorem level_bound (up : Bool) (a b : Board) (h : a≠[]) :
    divide up (mass a+level up b) (cap a) ≤ level up (a++b) := by
  cases a with
  | nil => contradiction
  | cons z a =>
    rw [List.cons_append,level]
    have e := (best (fun i =>
      divide up (mass (z::(a++b).take i)+level up ((a++b).drop i))
        (cap (z::(a++b).take i))) (a++b).length).2 a.length (by simp)
    simpa only [List.take_left,List.drop_left,maxVal] using e.1

theorem attains (up : Bool) (x : Board) (h : x≠[]) :
    ∃ a b : Board,x=a++b ∧ a≠[] ∧ level up x=divide up (mass a+level up b) (cap a) := by
  cases x with
  | nil => contradiction
  | cons z x =>
    let f := fun i => divide up (mass (z::x.take i)+level up (x.drop i)) (cap (z::x.take i))
    let i := first f x.length
    refine ⟨z::x.take i,x.drop i,by simp,by simp,?_⟩
    rw [level]
    rfl

theorem lower (a b : Board) (h : a≠[]) :
    mass a+lo b < (lo (a++b)+1)*(cap a+1) := by
  have g := level_bound false a b h
  exact (Nat.div_lt_iff_lt_mul (by omega : 0<cap a+1)).mp
    (Nat.lt_succ_of_le g)

theorem upper (a b : Board) (h : a≠[]) :
    mass a+hi b ≤ hi (a++b)*(cap a+1) := by
  have g := level_bound true a b h
  have e := (Nat.div_lt_iff_lt_mul (by omega : 0<cap a+1)).mp (Nat.lt_succ_of_le g)
  change mass a+hi b+cap a < (hi (a++b)+1)*(cap a+1) at e
  rw [Nat.add_mul] at e;omega

theorem hit_lo {x : Board} (h : x≠[]) :
    ∃ a b : Board,x=a++b ∧ a≠[] ∧ lo x*(cap a+1)≤mass a+lo b := by
  obtain ⟨a,b,e,w,g⟩ := attains false x h
  refine ⟨a,b,e,w,?_⟩
  exact (Nat.le_div_iff_mul_le (by omega : 0<cap a+1)).mp (Nat.le_of_eq g)

theorem hit_hi {x : Board} (h : x≠[]) :
    ∃ a b : Board,x=a++b ∧ a≠[] ∧ hi x*(cap a+1)≤mass a+hi b+cap a := by
  obtain ⟨a,b,e,w,g⟩ := attains true x h
  refine ⟨a,b,e,w,?_⟩
  exact (Nat.le_div_iff_mul_le (by omega : 0<cap a+1)).mp (Nat.le_of_eq g)

theorem smaller {a : Board} (h : a≠[]) (b : Board) : b.length<(a++b).length := by
  cases a with
  | nil => contradiction
  | cons => simp;omega

theorem adjacent (x : Board) : lo x≤hi x ∧ hi x≤lo x+1 := by
  induction e : x.length using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : x=[]
    · subst x;simp [lo,hi,level]
    constructor
    · obtain ⟨a,b,rfl,w,q⟩ := hit_lo h
      have p := upper a b w
      have g := (ih b.length (e ▸ smaller w b) b rfl).1
      exact Nat.le_of_mul_le_mul_right (show lo (a++b)*(cap a+1)≤hi (a++b)*(cap a+1)
        by omega) (by omega)
    · obtain ⟨a,b,rfl,w,q⟩ := hit_hi h
      have p := lower a b w
      have g := (ih b.length (e ▸ smaller w b) b rfl).2
      apply Classical.byContradiction;intro a0
      have u := Nat.mul_le_mul_right (cap a+1) (show lo (a++b)+1+1≤hi (a++b) by omega)
      rw [Nat.add_mul (lo (a++b)+1)] at u
      omega

end Nested
