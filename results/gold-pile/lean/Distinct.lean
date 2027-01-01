import Pairs
namespace PairGame
set_option maxHeartbeats 2800000

theorem order {a t w v u : Nat} (e : base a t v=base a w u)
    (l : t<w) : u≤v := by
  have n := bounded a t v
  have m := bounded a w u
  by_cases g : u≤v
  · exact g
  have r := Nat.mul_le_mul_left (a+1) (show v+1≤u by omega)
  omega

theorem distinct {a B q p t w v u : Nat} {x y : Board}
    (h : Valid a B) (m : Move a B x y)
    (s : Split a B x q t v) (f : Split a B y p w u) :
    base a t v≠base a w u := by
  intro eq
  have g : t%(a+1)=w%(a+1) := by rw [← small_mod a t v,eq,small_mod]
  have le : p≤q := by
    rw [s.count h,f.count h]
    have b : y.2/B≤x.2/B := Nat.div_le_div_right m.2.1
    have c : total y/(a+B)≤total x/(a+B) := Nat.div_le_div_right (by unfold Move at m;omega)
    unfold blocks;omega
  have e := s.size
  have j := f.size
  have i := s.blue
  have l := f.blue
  have hb := h.extra
  have b : total x=x.1+x.2 := rfl
  have c : total y=y.1+y.2 := rfl
  unfold Move at m
  rcases Nat.eq_or_lt_of_le le with a0|a0
  · subst p
    have z := order eq.symm (by omega)
    exact same_mod_gap (l:=0) g.symm (by omega) (by omega)
  · let n := q-p-1
    have r : q=p+(n+1) := by unfold n;omega
    rw [r,Nat.add_mul,Nat.succ_mul] at e i
    have b0 : t+n*(a+B)<w := by omega
    have z := order eq (by omega)
    have d := Nat.mul_le_mul_left n (show a+1≤a+B by omega)
    refine same_mod_gap (l:=n) g ?_ ?_
    · rw [Nat.mul_comm];omega
    · rw [Nat.mul_comm (a+1),Nat.succ_mul,Nat.mul_succ]
      rw [Nat.mul_add n] at e
      omega

end PairGame
