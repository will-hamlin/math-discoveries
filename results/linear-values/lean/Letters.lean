import Fibers

/-! Small tables for independent four- and eight-letter words. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {q t : Nat}

def Square (mul : Fin q → Fin q → Fin q) :=
    ∀ a b x y, a≠b →
      ((mul a x).val ^^^ (mul b x).val)=((mul a y).val ^^^ (mul b y).val) → x=y

set_option maxHeartbeats 0
set_option maxRecDepth 65536
def table4 (a x : Fin 4) : Fin 4 :=
  let rows : Array (Array (Fin 4)) := #[
    #[0,0,0,0],
    #[0,1,2,3],
    #[0,2,3,1],
    #[0,3,1,2]]
  (rows[a.val]?.getD #[])[x.val]?.getD 0

theorem square4 : Square table4 := by
  unfold Square; decide +kernel

def table8 (a x : Fin 8) : Fin 8 :=
  let rows : Array (Array (Fin 8)) := #[
    #[0,0,0,0,0,0,0,0],
    #[0,1,2,3,4,5,6,7],
    #[0,2,4,6,3,1,7,5],
    #[0,3,6,5,7,4,1,2],
    #[0,4,3,7,6,2,5,1],
    #[0,5,1,4,2,7,3,6],
    #[0,6,7,1,5,3,2,4],
    #[0,7,5,2,1,6,4,3]]
  (rows[a.val]?.getD #[])[x.val]?.getD 0

theorem square8 : Square table8 := by
  unfold Square; decide +kernel

def stamp {e : Nat} (mul : Fin (2^e) → Fin (2^e) → Fin (2^e))
    (a u x : Fin (2^e)) : Fin (2^e) :=
  ⟨(mul a x).val ^^^ u.val,Nat.xor_lt_two_pow (mul a x).isLt u.isLt⟩

theorem cancel {a b c d : Nat} (h : (a ^^^ b)=(c ^^^ d)) :
    (a ^^^ c)=(b ^^^ d) := by
  have s : a=c ^^^ (d ^^^ b) := by
    have t := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc,Nat.xor_self] using t
  rw [Nat.xor_comm a c,s,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_comm]

variable {e : Nat} {mul : Fin (2^e) → Fin (2^e) → Fin (2^e)}

theorem same_stamp {a x u v : Fin (2^e)}
    (h : stamp mul a u x=stamp mul a v x) : u=v := by
  have r := congrArg Fin.val h
  simp only [stamp] at r
  have c := congrArg (fun n => (mul a x).val ^^^ n) r
  exact Fin.ext (by simpa [←Nat.xor_assoc,Nat.xor_self] using c)

theorem distinct_stamp (s : Square mul) {a b x y u v : Fin (2^e)}
    (d : a≠b) (r : stamp mul a u x=stamp mul b v x)
    (l : stamp mul a u y=stamp mul b v y) : x=y := by
  have x1 := congrArg Fin.val r
  have x2 := congrArg Fin.val l
  simp only [stamp] at x1 x2
  exact s a b x y d ((cancel x1).trans (cancel x2).symm)

end
end StoneValues.Linear
