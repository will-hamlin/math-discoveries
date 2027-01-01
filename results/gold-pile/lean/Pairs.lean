import Std

/-! Red and blue counters. A move takes a positive total strictly
less than a+B, of which at most a are red. B is at least two for
a strictly larger total cap, but the formula also works for B=1. -/
namespace PairGame
set_option maxHeartbeats 2100000

abbrev Board := Nat × Nat

def total (x : Board) := x.1+x.2

def Move (a B : Nat) (x y : Board) :=
  y.1≤x.1 ∧ y.2≤x.2 ∧ x.1≤y.1+a ∧ total y<total x ∧ total x<total y+(a+B)

structure Valid (a B : Nat) : Prop where
  red : 0<a
  extra : 0<B

def blocks (a B : Nat) (x : Board) :=
  min (total x/(a+B)) (x.2/B)

structure Split (a B : Nat) (x : Board) (q t v : Nat) : Prop where
  size : total x=q*(a+B)+t
  blue : x.2=q*B+v
  bound : t<a+B ∨ v<B

theorem split_at {a B : Nat} (h : Valid a B) (x : Board) :
    Split a B x (blocks a B x) (total x-blocks a B x*(a+B)) (x.2-blocks a B x*B) := by
  let q := blocks a B x
  have hB := h.extra
  have u : q*(a+B)≤total x := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.min_le_left _ _)
  have w : q*B≤x.2 := (Nat.le_div_iff_mul_le hB).mp (Nat.min_le_right _ _)
  refine ⟨by change total x=q*(a+B)+(total x-q*(a+B));omega,
    by change x.2=q*B+(x.2-q*B);omega,?_⟩
  have p := Nat.mod_lt (total x) (show 0<a+B by omega)
  have r := Nat.mod_lt x.2 hB
  have e := Nat.mod_add_div (total x) (a+B)
  have j := Nat.mod_add_div x.2 B
  rw [Nat.mul_comm (a+B)] at e
  rw [Nat.mul_comm B] at j
  unfold q blocks at *
  rcases Nat.le_total (total x/(a+B)) (x.2/B) with l|l
  · rw [Nat.min_eq_left l];omega
  · rw [Nat.min_eq_right l];omega

theorem Split.count {a B q t v : Nat} {x : Board} (s : Split a B x q t v)
    (h : Valid a B) : q=blocks a B x := by
  have b := h.extra
  have p := s.size
  have e := s.blue
  have l := (Nat.le_div_iff_mul_le (show 0<a+B by omega)).mpr
      (show q*(a+B)≤total x by omega)
  have j := (Nat.le_div_iff_mul_le b).mpr (show q*B≤x.2 by omega)
  have u : blocks a B x≤q := by
    rcases s.bound with g|g
    · have z : total x/(a+B)<q+1 := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        rw [Nat.succ_mul];omega
      unfold blocks;omega
    · have z : x.2/B<q+1 := by
        apply (Nat.div_lt_iff_lt_mul b).mpr
        rw [Nat.succ_mul];omega
      unfold blocks;omega
  unfold blocks at *;omega

def base (a t v : Nat) := min t ((a+1)*v+t%(a+1))

def G (a B : Nat) (x : Board) :=
  let q := blocks a B x
  base a (total x-q*(a+B)) (x.2-q*B)

theorem Split.score {a B q t v : Nat} {x : Board} (s : Split a B x q t v)
    (h : Valid a B) : G a B x=base a t v := by
  simp only [G,← s.count h,s.size,s.blue,Nat.add_sub_cancel_left]

theorem small_mod (a t v : Nat) : base a t v%(a+1)=t%(a+1) := by
  unfold base
  rcases Nat.le_total t ((a+1)*v+t%(a+1)) with h|h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem bounded (a t v : Nat) : base a t v≤t ∧ base a t v<(a+1)*(v+1) ∧
    (base a t v<t → (a+1)*v≤base a t v) := by
  have := Nat.mod_lt t (show 0<a+1 by omega)
  unfold base
  rw [Nat.mul_succ];omega

theorem same_mod_gap {a u w l : Nat} (r : u%(a+1)=w%(a+1))
    (p : u+(a+1)*l<w) (q : w<u+(a+1)*(l+1)) : False := by
  have t := Nat.mod_add_div u (a+1)
  have v := Nat.mod_add_div w (a+1)
  rcases Nat.lt_or_ge (u/(a+1)+l) (w/(a+1)) with h|h
  · have e := Nat.mul_le_mul_left (a+1) (show u/(a+1)+(l+1)≤w/(a+1) by omega)
    rw [Nat.mul_add (a+1) (u/(a+1))] at e;omega
  · have e := Nat.mul_le_mul_left (a+1) h
    rw [Nat.mul_add (a+1) (u/(a+1))] at e;omega

end PairGame
