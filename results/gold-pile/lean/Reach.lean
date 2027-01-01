import Pairs
namespace PairGame
set_option maxHeartbeats 2500000

/-- One can reach each lower value while retaining q full blocks. -/
theorem reach {a B q t v z : Nat} {x : Board} (h : Valid a B)
    (s : Split a B x q t v) (e : z<base a t v) :
    ∃ y,Move a B x y ∧ G a B y=z := by
  let c := z/(a+1)
  have r : (a+1)*c+z%(a+1)=z := Nat.div_add_mod _ _
  have b := s.bound
  have g := bounded a t v
  have j : c≤v := by
    have l : z/(a+1)<v+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm];omega)
    unfold c;omega
  have w := s.size
  have p := s.blue
  have f : total x=x.1+x.2 := rfl
  rw [Nat.mul_add] at w
  by_cases n : t+c<z+v
  · let u := v+z-t
    have l : c<u ∧ u<v ∧ t+u=v+z := by
      have help (C T Z V : Nat) (n0 : T+C<Z+V) (t0 : Z<T) :
          C<V+Z-T ∧ V+Z-T<V ∧ T+(V+Z-T)=V+Z := by omega
      exact help c t z v n (by omega)
    let y : Board := (x.1,q*B+u)
    have y1 : y.1=x.1 := rfl
    have y2 : y.2=q*B+u := rfl
    have y3 : total y=y.1+y.2 := rfl
    have d : Split a B y q z u := ⟨by rw [Nat.mul_add];omega,y2,by omega⟩
    refine ⟨y,by unfold Move;omega,?_⟩
    rw [d.score h]
    have a0 := Nat.mul_le_mul_left (a+1) (show c≤u by omega)
    unfold base;omega
  · let d := t+c-(z+v)
    let i := d%(a+1)
    let u := z+(a+1)*(d/(a+1))
    have e0 : i+(a+1)*(d/(a+1))=d := Nat.mod_add_div _ _
    have m : i≤a := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have s0 : t+c=z+v+d := by unfold d;omega
    have l : u+v+i=t+c ∧ z≤u := by unfold u;omega
    have o : u%(a+1)=z%(a+1) := by unfold u;rw [Nat.add_mul_mod_self_left]
    have y0 : base a u c=z := by unfold base;rw [o];omega
    have q0 := Nat.mul_le_mul_right c (show 1≤a+1 by omega)
    have k : u<t := by
      by_cases h0 : u=t
      · rw [show c=v by omega,h0] at y0;omega
      · omega
    let y : Board := (x.1-i,q*B+c)
    have y1 : y.1=x.1-i := rfl
    have y2 : y.2=q*B+c := rfl
    have y3 : total y=y.1+y.2 := rfl
    have d0 : Split a B y q u c := ⟨by rw [Nat.mul_add];omega,y2,by omega⟩
    exact ⟨y,by unfold Move;omega,(d0.score h).trans y0⟩

end PairGame
