import Extremes

/-! A finite adjoint identity over the integers. By rescaling it also
applies to any rational terminal data. -/
namespace NoSplit

def balance (w f : Board) (i : Nat) := w i * f (i+1) + w (i+1) * f i
def mass (w : Board) : Nat → Int
  | 0 => 0
  | i+1 => mass w i + w (i+1)

theorem adjoint (w : Board) (n : Nat)
    (law : ∀ i, i < n → w i = ((i : Int)+1)*w (i+1) + w (i+2)) :
    balance w denomination n = w 0 + w 1 ∧ balance w price n = mass w n := by
  induction n with
  | zero => simp [balance,price,denomination,mass]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i h => law i (by omega))
    have l := law n (by omega)
    unfold balance at a b ⊢
    rw [mass,price.eq_3 n, denomination.eq_3 n]
    constructor <;> grind

/-- One endpoint gives six certified decimal places. -/
theorem six_places (j : Nat) (h : 10 ≤ j) :
    660100 * denomination j ≤ 1000000 * price j ∧
    1000000 * price j < 660101 * denomination j := by
  have b := enclosure h
  have d := positive j
  unfold err at b
  rw [show denomination 10 = 1257686 by decide, show price 10 = 830199 by decide] at b
  omega

end NoSplit
