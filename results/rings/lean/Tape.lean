import Core

/-! A full return to the initial registers proves the output at every
length. Bit j of the tape corresponds to length j+2. -/
namespace Rings.Packed
open Rooms
variable {m k p w : Nat}

def record (m : Nat) : Nat → Reg × Nat
  | 0 => (startReg m,0)
  | k+1 =>
    let q := record m k
    let a := free m q.1
    ((q.1.2,maxes m a),q.2 ||| (if openingBit m a then 2^k else 0))

theorem record_ok (m k : Nat) :
    (record m k).1 = atTime m k ∧ (record m k).2 < 2^k ∧
    ∀ j, j<k → (bit (record m k).2 j ↔ First (ring (j+2)) m) := by
  induction k with
  | zero => simp [record,atTime]
  | succ k ih =>
    have st : record m (k+1) =
        (update m (record m k).1,
          (record m k).2 ||| (if flash m (record m k).1 then 2^k else 0)) := rfl
    rw [st]
    simp only [ih.1,atTime]
    have lt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨trivial,Nat.or_lt_two_pow (Nat.lt_trans ih.2.1 lt) ?_,?_⟩
    · split
      · exact lt
      · exact Nat.two_pow_pos _
    intro j hj
    rw [bor]
    by_cases he : k=j
    · subst j
      have hz : ¬bit (record m k).2 k := by simp [bit,Nat.testBit_lt_two_pow ih.2.1]
      rw [←output,or_iff_right hz]
      split <;> simp_all
    · rw [ih.2.2 j (by omega)]
      split <;> simp [he]

theorem reset (h : atTime m p = startReg m) (k : Nat) : atTime m (k+p) = atTime m k := by
  induction k with
  | zero => rw [Nat.zero_add,h,atTime]
  | succ k ih => rw [Nat.succ_add,atTime,atTime,ih]

theorem residue (hp : 0 < p) (h : atTime m p = startReg m) (k : Nat) :
    atTime m k = atTime m (k%p) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k<p
    · rw [Nat.mod_eq_of_lt hk]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hk),
      ← ih (k-p) (by omega),← reset h (k-p), Nat.sub_add_cancel (by omega)]

def check (m p w : Nat) :=
  let r := record m p
  decide (0 < p) && r.1 == startReg m && r.2 == w &&
    (openingBit m (nonzero m) == w.testBit (p-1))

def Exact (m p w : Nat) := ∀ n, 0 < n →
  (First (ring n) m ↔ bit w ((n+p-2)%p))

theorem checked (h : check m p w = true) : 0 < p ∧ w < 2^p ∧ Exact m p w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,e⟩,hw⟩,first⟩ := h
  obtain ⟨st,l,out⟩ := record_ok m p
  rw [st] at e
  subst w
  refine ⟨hp,l,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [show 0+1+p-2=p-1 by omega,Nat.mod_eq_of_lt (by omega : p-1<p)]
      rw [←atOne,first]
      rfl
    | succ k =>
      rw [show k+1+1+p-2=k+p by omega, Nat.add_mod_right, out _ (Nat.mod_lt _ hp),
          ← output,← output,residue hp e k]

end Rings.Packed
