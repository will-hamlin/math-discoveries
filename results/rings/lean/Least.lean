import Tape

/-! A shorter pattern, even one valid only after an arbitrary initial
stretch, would match a nonzero rotation of the entire answer word. -/
namespace Rings
open Rooms
def Eventually (m k : Nat) : Prop :=
  ∃ c, ∀ n, c ≤ n → (First (ring (n+k)) m ↔ First (ring n) m)
def Least (m p : Nat) : Prop :=
  0 < p ∧ (∀ n, 0 < n → (First (ring (n+p)) m ↔ First (ring n) m)) ∧
    ∀ k, 0 < k → Eventually m k → p ≤ k

namespace Packed
variable {m k p w : Nat}

def window (p w k : Nat) := ((w ||| (w <<< p)) >>> k) &&& (2^p-1)
def primitive (p w : Nat) :=
  (List.range p).all fun k => k == 0 || window p w k != w

theorem window_iff (hw : w < 2^p) (hk : k < p) {j : Nat} (hj : j < p) :
    bit (window p w k) j ↔ bit w ((k+j)%p) := by
  rw [window,band,bit_string,bit_right,bor,bit_left,and_iff_left hj]
  by_cases h : k+j < p
  · rw [Nat.mod_eq_of_lt h,or_iff_left]
    exact fun h' => Nat.not_le_of_lt h h'.1
  · have ge := Nat.le_of_not_gt h
    have zero : ¬bit w (k+j) := by simp [bit,below hw ge]
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega : k+j-p<p)]
    simp [zero,ge]

theorem order (hp : 0 < p) (hw : w < 2^p) (e : Exact m p w)
    (h : primitive p w = true) : Least m p := by
  refine ⟨hp,?_,?_⟩
  · intro n hn
    rw [e _ (by omega),e _ hn,show n+p+p-2=n+p-2+p by omega,Nat.add_mod_right]
  intro k hk t
  obtain ⟨c,t⟩ := t
  apply Nat.le_of_not_gt
  intro lt
  have rot : window p w k = w := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    change bit (window p w k) j ↔ bit w j
    by_cases hj : j < p
    · rw [window_iff hw lt hj]
      have hc : c ≤ p*c := Nat.le_mul_of_pos_left _ hp
      have u := t (j+2+p*c) (by omega)
      rw [e _ (by omega),e _ (by omega),
          show j+2+p*c+k+p-2=k+j+p+p*c by omega,
          show j+2+p*c+p-2=j+p+p*c by omega,
          Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
          Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hj] at u
      exact u
    · rw [window,band,bit_string]
      have hn : ¬bit w j := by simp [bit,below hw (by omega : p ≤ j)]
      simp [hj,hn]
  have bad := List.all_eq_true.mp h k (List.mem_range.mpr lt)
  simp [rot, Nat.ne_of_gt hk] at bad

theorem minimal (e : check m p w = true) (h : primitive p w = true) : Least m p :=
  order (checked e).1 (checked e).2.1 (checked e).2.2 h

end Packed
end Rings
