import Grid

/-! Decode the guard planes and the fifteen possible shifts. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

variable {c d i j s t r w : Nat}

theorem off_end (e : w >>> s=0) (u : s≤j) : w.testBit j=false := by
  have h := congrArg (fun z : Nat => z.testBit (j-s)) e
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le u] at h
  simpa using h

theorem tile_bit (h : w >>> s=0) (l : t<s) (v : i≤n) :
    (tiles s w n).testBit (s*i+t)=true ↔ 0<i ∧ w.testBit t=true := by
  induction n generalizing i with
  | zero =>
    have e : i=0 := by omega
    simp [tiles,e]
  | succ n ih =>
    cases i with
    | zero =>
      rw [tiles,Nat.testBit_shiftLeft]
      simp [Nat.not_le.mpr l]
    | succ i =>
      rw [tiles,Nat.testBit_shiftLeft,Nat.mul_succ]
      rw [show s*i+s+t-s=s*i+t by omega,decide_eq_true (by omega),Bool.true_and,
        Nat.testBit_or,Bool.or_eq_true,ih (by omega)]
      by_cases e : i=0
      · simp [e]
      have g : s≤s*i+t := by
        have z := Nat.mul_le_mul_left s (show 1≤i by omega)
        omega
      rw [off_end h g]
      simp [show 0<i by omega]

def InBox (a b c d : Nat) := a≤24 ∧ b≤57 ∧ c≤68 ∧ d≤94
def Active (a b c d : Nat) := 0<a ∧ 0<b ∧ 0<c ∧ 0<d

theorem grid_bit (h : InBox a b c d) :
    grid.testBit (addr a b c d)=true ↔ Active a b c d := by
  unfold InBox at h
  have first : A.testBit a=true ↔ 0<a := by
    have z : (List.range 25).all (fun i => A.testBit i == decide (0<i))=true := by decide
    have q := List.all_eq_true.mp z a (List.mem_range.mpr (by omega))
    have v : A.testBit a=decide (0<a) := by simpa using q
    rw [v,decide_eq_true_eq]
  unfold grid addr
  rw [Nat.add_comm _ (100050*d),tile_bit (show C >>> 100050=0 by decide +kernel) (by omega) (by omega)]
  unfold C
  rw [Nat.add_comm _ (1450*c),tile_bit (show B >>> 1450=0 by decide +kernel) (by omega) (by omega)]
  unfold B
  rw [Nat.add_comm a (25*b),tile_bit (show A >>> 25=0 by decide) (by omega) (by omega),first]
  unfold Active
  omega

theorem fan_bit (ps : List Quad) (w j : Nat) :
    (fan w ps).testBit j=true ↔
    ∃ p, p∈ps ∧ offset p≤j ∧ w.testBit (j-offset p)=true := by
  induction ps with
  | nil => simp [fan]
  | cons p ps ih =>
    simp only [fan, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih,List.mem_cons]
    constructor
    · rintro (t|⟨u,l,v⟩)
      · exact ⟨_,.inl rfl,t⟩
      · exact ⟨_,.inr l,v⟩
    · rintro ⟨p,(rfl|l),v⟩
      · exact .inl v
      · exact .inr ⟨p,l,v⟩

end
end PileCodes
