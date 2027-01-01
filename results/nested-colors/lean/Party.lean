import Classify
namespace Nested
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

/-- A play in which no player passes up an available win. A turn is
permitted exactly when the starting or ending position is losing. -/
inductive Careful : Board → Nat → Prop
  | finish {x} : mass x=0 → Careful x 0
  | move {x y n} : go x y → (length x%2=0 ∨ length y%2=0) →
      Careful y n → Careful x (n+1)

theorem duration {x : Board} {n : Nat} (h : Careful x n) :
    n=prediction x := by
  induction h with
  | finish q => have := zero q;unfold prediction;omega
  | @move x y n g e _ ih =>
    have j := no_choice g e
    rw [formula,formula] at j;omega

theorem exists_play (x : Board) : Careful x (length x) := by
  induction e : mass x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases t : mass x=0
    · have := zero t
      have z : length x=0 := by rw [formula,prediction];omega
      rw [z];exact .finish t
    have a : 0<length x := by
      obtain ⟨y,g⟩ := play (show 0<mass x by omega)
      by_cases w : length x=0
      · have := (law x).delay (by omega) _ ⟨y,g,rfl⟩;omega
      · omega
    obtain ⟨_,⟨y,g,rfl⟩,w⟩ := (law x).next a
    rw [w]
    exact .move g (by omega) (ih _ (by have := g.2;omega) y rfl)

theorem exact_duration (x : Board) (n : Nat) :
    Careful x n ↔ n=prediction x := by
  constructor
  · exact duration
  · intro h;rw [h,← formula];exact exists_play x

/-- The rounded recurrence with just two colors. Red has quota p+1
and the combined quota is p+q+2. -/
theorem pair (up : Bool) (r b p q : Nat) :
    level up [(r,p),(b,q)] =
    max (divide up (r+divide up b (q+1)) (p+1)) (divide up (r+b) (p+q+2)) := by
  simp [level,maxVal,first,cap,mass,show p+1+(q+1)=p+q+2 by omega]
  split <;> simp [level,maxVal,first,cap,mass,show p+1+(q+1)=p+q+2 by omega] <;> omega

def two (r b : Nat) : Board := [(r,1),(b,1)]

def calcTwo (r b : Nat) :=
  max ((r+b)/5) ((r+b/3)/3) + max ((r+b+4)/5) ((r+(b+2)/3+2)/3)

theorem pair_length (r b : Nat) : length (two r b)=calcTwo r b := by
  rw [formula,prediction,lo,hi,two,pair,pair]
  simp only [divide,calcTwo,if_true,Bool.false_eq_true,if_false,Nat.add_zero]
  rw [Nat.max_comm,Nat.max_comm ((r+(b+2)/3+2)/3)]

theorem new_year : length (two 1002 1025)=895 ∧
    length (two 998 1029)=894 ∧
    (∀ n,Careful (two 1002 1025) n ↔ n=895) := by
  have a : length (two 1002 1025)=895 := by rw [pair_length];decide +kernel
  refine ⟨a,by rw [pair_length];decide +kernel,?_⟩
  intro n;rw [exact_duration,← formula,a]

theorem moves_2027 (r b : Nat) (m : 1≤r+b) (p : r≤2) (q : r+b≤4) :
    go (two 1002 1025) (two (1002-r) (1025-b)) ∧
    (length (two (1002-r) (1025-b))%2=0 ↔ r=2 ∧ b=2) := by
  constructor
  · unfold go two
    exact ⟨.cons (by omega) (by omega) (.cons (by omega) (by omega) (.nil _)),
      by simp only [mass];omega⟩
  · have e : (List.range 3).all (fun a => (List.range 5).all (fun d =>
        decide (1≤a+d → a+d≤4 →
          (calcTwo (1002-a) (1025-d)%2=0 ↔ a=2 ∧ d=2))))=true := by decide +kernel
    rw [pair_length]
    have z := List.all_eq_true.mp e r (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp z b (List.mem_range.mpr (by omega))) m q

theorem forced (y : Board) (h : go (two 1002 1025) y) :
    length y%2=0 ↔ y=two 1000 1023 := by
  obtain ⟨g,t⟩ := h
  unfold two at g t
  cases g with
  | @cons _ _ _ i _ _ p q g =>
    cases g with
    | @cons _ _ _ j _ _ u v g =>
      cases g
      simp only [mass] at t
      have f := (moves_2027 (1002-i) (1025-j) (by omega) (by omega) (by omega)).2
      rw [show 1002-(1002-i)=i by omega,show 1025-(1025-j)=j by omega] at f
      unfold two at f ⊢
      apply Iff.trans f
      simp [List.cons.injEq,Prod.mk.injEq]
      omega

end Nested
