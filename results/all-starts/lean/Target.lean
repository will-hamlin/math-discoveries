import ExactLength


/-! The terminal expansion, its price and the candidate extra turn. -/
namespace NoSplit

variable {x y : Board} {N P t : Int} {i j k b : Nat} {d : Bool}

structure Target (N P : Int) (y : Board) : Prop where
  good : Good y
  zero : y 0 = 0
  stop : Terminal y
  rep : Represents y N
  bill : Account y P

/-- Exactly one unit, and j is the first occupied box after it. -/
def Low (x : Board) (j : Nat) :=
  2 ≤ j ∧ x 1 = 1 ∧ 1 ≤ x j ∧ ∀ i, 2 ≤ i → i < j → x i = 0

def Exception (y : Board) := ∃ j, Low y j ∧ j%4 = 1

def Bonus (y : Board) (u : Int) :=
  0 ≤ u ∧ u ≤ 1 ∧ (u = 1 ↔ Exception y)

theorem Low.unique (h : Low x i) (p : Low x j) : i = j := by
  obtain ⟨a,_,c,t⟩ := h
  obtain ⟨u,_,v,w⟩ := p
  by_cases lt : i < j
  · have := w i a lt
    omega
  by_cases gt : j < i
  · have := t j u gt
    omega
  omega

theorem Target.below_eq (a : Target N P y) (g : Good x) (z : x 0 = 0)
    (e : Terminal x) (k : Nat)
    (h : dot denomination x k = dot denomination y k) :
    ∀ i, i < k → x i = y i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [dot, dot] at h
    have l := term_prefix e z k
    have r := term_prefix a.stop a.zero k
    have nl := positive_value g k
    have nr := positive_value a.good k
    have p : 0 ≤ denomination k := by have := positive k; omega
    have same : x k = y k := by
      by_cases lt : x k < y k
      · have s := Int.mul_le_mul_of_nonneg_right (show x k+1 ≤ y k by omega) p
        rw [Int.add_mul,Int.one_mul] at s
        omega
      by_cases gt : y k < x k
      · have s := Int.mul_le_mul_of_nonneg_right (show y k+1 ≤ x k by omega) p
        rw [Int.add_mul,Int.one_mul] at s
        omega
      omega
    rw [same] at h
    intro i hi
    by_cases eq : i = k
    · rwa [eq]
    · exact ih (by omega) i (by omega)

theorem Target.identify (a : Target N P y) (g : Good x) (z : x 0 = 0)
    (e : Terminal x) (r : Represents x N) (c : Account x t) :
    x = y ∧ t = P := by
  obtain ⟨l,p⟩ := r
  obtain ⟨k,q⟩ := a.rep
  have eq : x = y := by
    funext i
    apply a.below_eq g z e (l+k+i+1) _ i (by omega)
    rw [p _ (by omega),q _ (by omega)]
  subst x
  obtain ⟨m,s⟩ := c
  obtain ⟨n,t⟩ := a.bill
  exact ⟨rfl,(s (m+n) (by omega)).symm.trans (t _ (by omega))⟩

theorem dummy_step (z : x 0 = 0) (e : Active x i) : step x i 0 = 0 := by
  have := e.1
  simp only [step, change, single, z, prev]
  grind

theorem immobile (x : Board) (hi : 2 ≤ i) (hu : j+1 < i ∨ i+1 < j) :
    step x i j = x j := by
  simp only [step,change,single,prev]
  grind

theorem no_high (v : Capped x) (t : x 2 ≤ 2) : ∀ i, ¬Split x i := by
  intro i h
  obtain ⟨s,p⟩ := h
  by_cases z : i = 2
  · subst i; omega
  · have := v i (by omega)
    omega

theorem active_bounded (f : Budget x b) (g : Good x) (h : Active x i) : i ≤ b+1 := by
  by_cases hi : 2 ≤ i
  · have p := (h.high hi).1
    have nn : ∀ j, 0 ≤ dot (fun _ => 1) x j := by
      intro j
      induction j with
      | zero => exact Int.le_refl _
      | succ j ih => rw [dot,Int.mul_one]; have := g j; omega
    have s := f (i+1)
    rw [dot,Int.mul_one] at s
    have := nn i
    omega
  · omega

theorem highest {i : Nat} (f : Budget x b) (g : Good x) (h : Active x i) :
    ∃ j, Active x j ∧ ∀ k, Active x k → k ≤ j := by
  by_cases p : ∃ k, Active x k ∧ i < k
  · obtain ⟨k,e,t⟩ := p
    exact highest f g e
  · exact ⟨i,h,fun k e => Nat.le_of_not_gt (fun t => p ⟨k,e,t⟩)⟩
termination_by b+1-i
decreasing_by have := active_bounded f g e; omega

end NoSplit


namespace NoSplit

variable {x y : Board} {N P t : Int} {i j k b : Nat} {d : Bool}

theorem target_from (f : Budget x b) (g : Good x) (z : x 0 = 0)
    (c : ∀ i, 2 ≤ i → x i ≤ (i : Int)) (r : Represents x N) (t₀ : Account x t) :
    ∃ y P, Target N P y := by
  induction b generalizing x t with
  | zero =>
    exact ⟨x,t,g,z,⟨fun i h => Nat.lt_irrefl 0 (f.drop g h).1,
      no_high (fun i a => c i (by omega)) (c 2 (by decide))⟩,r,t₀⟩
  | succ b ih =>
    by_cases p : ∃ i, Active x i
    · obtain ⟨i,a⟩ := p
      obtain ⟨j,h,maximal⟩ := highest f g a
      apply ih (f.drop g h).2 (step_good g h) (dummy_step z h) _ (r.step_rep h) (t₀.raise h)
      intro u hu
      by_cases eq : u = j+1
      · subst u
        rw [step_up _ h.1]
        have pos := h.1
        have coin : 1 ≤ x j := by
          by_cases one : j = 1
          · subst j
            have root : 2 ≤ x 1 := h.2
            omega
          have := (h.high (by omega)).1
          omega
        have l : ¬Active x (j+1) := fun s => Nat.not_succ_le_self _ (maximal _ s)
        rw [active_iff _ hu, Nat.add_sub_cancel] at l
        omega
      · exact Int.le_trans (elsewhere _ _ _ eq) (c u hu)
    · exact ⟨x,t,g,z,⟨fun i h => p ⟨i,h⟩,
        no_high (fun i a => c i (by omega)) (c 2 (by decide))⟩,r,t₀⟩

theorem init_inv (d : Bool) (N : Int) (pos : 0 ≤ N) : Inv d (start N) := by
  have := extra_bounds d
  constructor
  · intro u; unfold start; split <;> omega
  · simp [start]
  · intro u hu
    simp [start, show u ≠ 1 by omega]
  · simp only [start]; split <;> omega
  · intro j hj a
    have t := (a.high (by omega)).1
    rw [start, if_neg (by omega)] at t
    omega

theorem target_exists (N : Int) (pos : 0 ≤ N) : ∃ y P, Target N P y := by
  have v := init_inv true N pos
  apply target_from (budget_start _ pos) v.good v.dummy _ (start_rep _) (start_account _)
  intro i h
  simp [start,show i ≠ 1 by omega]

/-- Only S2 will be used by the strategy. The general difference vector
records every legal split, including all opponent options. -/
def divide (x : Board) (j : Nat) : Board :=
  fun u => x u + change j u - change (j-1) u

inductive MoveTo (x : Board) : Board → Prop where
  | join (i : Nat) (h : Active x i) : MoveTo x (step x i)
  | split (i : Nat) (h : Split x i) : MoveTo x (divide x i)

/-- A last-move win certificate of specified depth. True means the player
following the strategy is to move. At a false node every reply is covered. -/
inductive Tree : Bool → Board → Int → Prop where
  | done {d : Bool} {x : Board} (h : Terminal x) : Tree d x 0
  | choose {x y : Board} {t : Int} (m : MoveTo x y) (next : Tree false y t) : Tree true x (t+1)
  | cover {x : Board} {t : Int} (ex : ∃ y, MoveTo x y)
      (all : ∀ y, MoveTo x y → Tree true y t) : Tree false x (t+1)

theorem all_moves (ex : ∃ i, Active x i) (ns : ∀ i, ¬Split x i)
    (go : ∀ i, Active x i → Tree (!d) (step x i) t) : Tree d x (t+1) := by
  obtain ⟨i,a⟩ := ex
  cases d with
  | true => exact .choose (.join i a) (go i a)
  | false =>
    refine .cover ⟨_, .join i a⟩ ?_
    intro z p
    cases p with
    | join j h => exact go j h
    | split j h => exact False.elim (ns _ h)

end NoSplit
