import Interval
import Policy

/-! Specialization to coefficients 1, 2, 3, ... . -/
namespace Ostrowski.Rules
open Move

def linear : Rules := ⟨fun i => (i : Int)+1, by intro i; omega⟩

def charge : Move → Nat
  | split _ => 0
  | combine i => i

def fee : List Move → Nat
  | [] => 0
  | m :: ms => charge m + fee ms

def count (x : Board) (n : Nat) := val (fun _ => 1) x n

theorem place_loss (i n : Nat) (h : i+1 < n) :
    count (linear.change (place i)) n = -((i : Int)+1) := by
  have one : linear.change (place i) =
      fun u => dot (i+1) 1 u - (dot i ((i : Int)+1) u + dot (i-1) 1 u) := by
    funext u
    simp only [change, place_need, place_give, dot, window, linear]
  unfold count
  rw [one, val_sub, val_add, val_dot, val_dot, val_dot, if_pos h,
    if_pos (show i < n by omega), if_pos (show i-1 < n by omega)]
  simp
  <;> omega

theorem loss (m : Move) (ok : m ≠ combine 0) (n : Nat) (h : lastBox m + 1 < n) :
    count (linear.change m) n = -((charge m : Int)+1) := by
  cases m with
  | combine i =>
    have e : place i = combine i := if_neg (fun s => ok (by rw [s]))
    rw [← e]
    have a := place_loss i n h
    rw [e] at a ⊢
    exact a
  | split j =>
    cases j with
    | zero => exact place_loss 0 n h
    | succ j =>
      have v : linear.change (split (j+1)) =
          fun u => linear.change (place (j+1)) u - linear.change (place j) u :=
        funext (linear.difference (j+1))
      have a := place_loss (j+1) n h
      simp only [lastBox] at h
      have b := place_loss j n (by omega)
      unfold count at a b ⊢
      rw [v, val_sub, a, b, charge]
      omega

theorem account {x : Board} {ms : List Move} (l : linear.Legal x ms) :
    ∃ t, ∀ n, t ≤ n →
      count (linear.run x ms) n + (ms.length : Int) + (fee ms : Int) = count x n := by
  induction ms generalizing x with
  | nil => exact ⟨0, fun n _ => by simp [run,fee]⟩
  | cons m ms ih =>
    rw [Legal] at l
    obtain ⟨t, e⟩ := ih l.2
    refine ⟨t+lastBox m+2, fun n h => ?_⟩
    have d := e n (by omega)
    have c := loss m l.1.1 n (by omega)
    unfold count at d c ⊢
    unfold step at d
    rw [val_add] at d
    rw [run, List.length_cons, fee]
    unfold step
    omega

theorem exact_maximum (n : Nat) :
    ∃ ms, linear.Policy (start n) ms ∧
      (∀ zs, linear.Legal (start n) zs → zs.length ≤ ms.length) ∧
      ∃ t, ∀ u, t ≤ u →
        count (linear.run (start n) ms) u + (ms.length : Int) + (fee ms : Int) = (n : Int) := by
  have f := linear.start_budget n
  obtain ⟨zs, b⟩ := best_exists linear f
  obtain ⟨ms, p⟩ := policy_exists linear f
  have a := (p.optimal b).1
  obtain ⟨t, e⟩ := account a.1
  refine ⟨ms, p, a.2, t+1, fun u h => ?_⟩
  rw [e u (by omega)]
  unfold count start
  rw [val_dot, if_pos (by omega), Int.mul_one]

end Ostrowski.Rules
