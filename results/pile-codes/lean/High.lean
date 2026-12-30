import Code
import Edge

/-! The exact top two labels on all weakly superincreasing lists.
The one-short calculation itself does not require this hypothesis. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def Weak : List Nat → Prop
  | [] => True
  | n::x => x.sum≤n ∧ Weak x

def Peak : List Nat → Prop
  | [] => True
  | [n] => n%2=1
  | n::m::x => n%2=0 ∧ Peak (m::x)

theorem relax (s : Spread x) : Weak x := by
  induction x with
  | nil => trivial
  | cons n x ih =>
    rw [Spread] at s
    exact ⟨Nat.le_of_lt s.1,ih s.2⟩

theorem peak_odds (u : x≠[]) (p : Peak x) : odds x=1 := by
  induction x with
  | nil => contradiction
  | cons n x ih =>
    cases x with
    | nil => simpa [odds,Peak] using p
    | cons k z =>
      rw [Peak] at p
      rw [odds,p.1,ih (by simp) p.2]

theorem strict (s : Weak x) (p : Peak x) : Spread x := by
  induction x with
  | nil => trivial
  | cons n x ih =>
    rw [Weak] at s
    rw [Spread]
    cases x with
    | nil =>
      rw [Peak] at p
      exact ⟨by simp; omega, trivial⟩
    | cons k z =>
      rw [Peak] at p
      have a := peak_odds (by simp) p.2
      have b := counts (k::z)
      exact ⟨by omega,ih s.2 p.2⟩

theorem top (w : Weak x) : g x+1=2^x.length ↔ Peak x := by
  induction x with
  | nil => simp [empty, Peak]
  | cons n x ih =>
    rw [Weak] at w
    rw [List.length_cons,Nat.pow_succ]
    have e := halve x n w.1
    specialize ih w.2
    cases x with
    | nil =>
      have u := zero [n]
      simp only [odds, List.length_nil, empty, Nat.pow_zero, Peak] at *
      omega
    | cons k z =>
      rw [Peak]
      have c := counts (k::z)
      constructor
      · intro l
        have p := ih.mp (by omega)
        have a := peak_odds (by simp) p
        have b := exact_tail a w.1
        exact ⟨by omega,p⟩
      · rintro ⟨r,p⟩
        have t := ih.mpr p
        have a := peak_odds (by simp) p
        have b := exact_tail a w.1
        omega

theorem next (w : Weak x) (u : x≠[]) (v : x.sum≤n) :
    g (n::x)+2=2^(n::x).length ↔ Peak x ∧ n%2=1 := by
  rw [List.length_cons,Nat.pow_succ]
  have e := halve x n v
  have d := top w
  have c := counts x
  constructor
  · intro t
    have p := d.mp (by omega)
    have a := peak_odds u p
    have b := exact_tail a v
    exact ⟨p,by omega⟩
  · rintro ⟨p,r⟩
    have t := d.mpr p
    have a := peak_odds u p
    have b := exact_tail a v
    omega

theorem jump (s : Weak x) (p : Peak x) (u : x≠[]) :
    g ((x.sum-1)::x)=1 ∧ g (x.sum::x)+2=2^(x.length+1) ∧
    g ((x.sum+1)::x)+1=2^(x.length+1) := by
  have a := peak_odds u p
  have d := counts x
  have k := (top s).mpr p
  have b := at_sum a
  have c := exact_tail (n:=x.sum+1) a (by omega)
  rw [Nat.pow_succ]
  exact ⟨one_short a (by omega),by omega,by omega⟩

end
end PileCodes
