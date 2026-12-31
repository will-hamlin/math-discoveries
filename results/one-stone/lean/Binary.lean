import Kernels

/-! With ordinary values confined to 0 and 1 throughout the game,
a single integer (the maximum remaining play length) gives every
selective value. -/
namespace Selective

open Many
variable {α : Type} {R : Arena α} {x y : α} {d k i : Nat}

def Binary (R : Arena α) := ∀ x, g R x ≤ 1

theorem flips (_b : Binary R) (h : R.turn x y) : g R x ≠ g R y := by
  have no : V R 0 y ≠ V R 0 x := miss (.game (Nat.le_refl _) h)
  exact Ne.symm no

theorem parity (b : Binary R) (x : α) : g R x=R.depth x%2 := by
  induction eq : R.depth x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases e : n=0
    · have := Many.small R x
      omega
    obtain ⟨y,h,t⟩ := R.longest x (by omega)
    have := ih (R.depth y) (by omega) y rfl
    have := b x
    have := flips b h
    omega

def line (k d : Nat) := k+min d (k+(k+d)%2)

theorem color (k d : Nat) : line k d % 2 = (k+d)%2 := by
  unfold line
  by_cases l : d ≤ k+(k+d)%2
  · rw [Nat.min_eq_left l]
  rw [Nat.min_eq_right (by omega)]
  omega

theorem avoid {l : Nat} (ki : i≤k) (e : l<d) (p : d%2≠l%2) :
    line i l ≠ line k d := by
  by_cases q : i=k
  · subst i
    intro eq
    have := congrArg (·%2) eq
    rw [color,color] at this
    omega
  have small : line i l ≤ i+l ∧ line i l ≤ 2*i+1 := by
    unfold line
    omega
  unfold line
  by_cases w : d ≤ k+(k+d)%2
  · rw [Nat.min_eq_left w]
    unfold line at small
    omega
  rw [Nat.min_eq_right (by omega : k+(k+d)%2≤d)]
  unfold line at small
  omega

set_option maxHeartbeats 800000 in
theorem formula (b : Binary R) (k : Nat) (x : α) :
    V R k x = line k (R.depth x) := by
  induction eq : k+R.depth x using Nat.strongRecOn generalizing k x with
  | ind n ih =>
    by_cases zero : k=0
    · subst k
      change g R x=line 0 _
      rw [parity b]
      unfold line
      omega
    by_cases above : line k (R.depth x) < V R k x
    · obtain ⟨i,y,c,m,e⟩ := found above
      cases m with
      | last _ h => omega
      | first l =>
        have w : V R i x=line k (R.depth x) := e
        rw [ih _ (by omega) i x rfl] at w
        unfold line at w
        omega
      | game l h =>
        have u := R.down h
        have p := flips b h
        rw [parity b,parity b] at p
        have w : V R i y=line k (R.depth x) := e
        rw [ih _ (by omega) i y rfl] at w
        exact False.elim (avoid l u p w)
    have prev := ih (k-1+R.depth x) (by omega) (k-1) x rfl
    have gt : V R (k-1) x < V R k x := strict (by omega) _ _
    by_cases e : R.depth x=0
    · unfold line at *
      omega
    obtain ⟨y,h,t⟩ := R.longest x (by omega)
    have a := ih (k+R.depth y) (by omega) k y rfl
    have r := ih (k-1+R.depth y) (by omega) (k-1) y rfl
    have s : V R k y ≠ V R k x := miss (.game (Nat.le_refl _) h)
    have q : V R (k-1) y ≠ V R k x := miss (.game (by omega) h)
    unfold line at *
    omega

theorem same (b : Binary R) (k : Nat) (x y : α) :
    V R k x = V R k y ↔
      min (R.depth x) k = min (R.depth y) k ∧ R.depth x%2=R.depth y%2 := by
  rw [formula b,formula b]
  unfold line
  omega

theorem earlier (b : Binary R) (h : i≤k) (e : V R k x = V R k y) : V R i x = V R i y := by
  rw [same b] at e ⊢
  omega

theorem criterion (b : Binary R) (root : Nat → α) (k : Nat) :
    Periodic (fun n => V R k (root n)) ↔
    Periodic (fun n => (min (R.depth (root n)) k,R.depth (root n)%2)) := by
  unfold Periodic
  simp only [same b,Prod.mk.injEq]

theorem chain (b : Binary R) (p : R.depth x=k) (q : R.depth y=k+2) :
    (∀ i, i≤k → V R i x=V R i y) ∧
    V R (k+1) x=2*k+1 ∧ V R (k+1) y=2*k+3 := by
  simp only [formula b,p,q,line]
  exact ⟨fun i l => by omega,by omega,by omega⟩

end Selective
