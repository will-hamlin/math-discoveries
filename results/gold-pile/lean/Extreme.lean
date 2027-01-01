import Gold
namespace PairGame
set_option maxHeartbeats 3100000

theorem high {a B t v : Nat} (h : Valid a B) (b : 2≤B)
    (l : t<a+B ∨ v<B) : base a t v+1=(a+1)*B ↔
    v+1=B ∧ ∃ j : Nat,t+1=(a+1)*B+(a+1)*j := by
  have f := bounded a t v
  have r := h.red
  constructor
  · intro e
    have m : a+B≤base a t v := by
      have q := Nat.mul_le_mul_left a b
      rw [Nat.add_mul a 1 B] at e
      rw [Nat.mul_two] at q;omega
    have u : v+1=B := by
      have v0 : v<B := by omega
      by_cases g : v+1=B
      · exact g
      have w := Nat.mul_le_mul_left (a+1) (show v+1+1≤B by omega)
      rw [Nat.mul_succ] at w;omega
    have z : B-1≤t/(a+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm,← u,Nat.add_sub_cancel]
      rw [← u,Nat.mul_succ] at e;omega
    have p := small_mod a t v
    have q : base a t v=a+(a+1)*v := by rw [← u,Nat.mul_succ] at e;omega
    rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show a<a+1 by omega)] at p
    have y := Nat.mod_add_div t (a+1)
    have j : t/(a+1)=v+(t/(a+1)-v) := by omega
    refine ⟨u,t/(a+1)-v,?_⟩
    have z0 := congrArg (fun k => (a+1)*k) j
    rw [Nat.mul_add] at z0
    rw [← u,Nat.mul_succ];omega
  · rintro ⟨rfl,⟨j,e⟩⟩
    rw [Nat.mul_succ] at e ⊢
    have m : t=a+(a+1)*(v+j) := by rw [Nat.mul_add];omega
    have q : t%(a+1)=a := by rw [m,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    rw [base,q];omega

/-- Characterize all colored boards that require the largest gold pile. -/
theorem extreme {a B : Nat} (h : Valid a B) (b : 2≤B) (x : Board) :
    G a B x+1=(a+1)*B ↔ ∃ q j : Nat,
      x.1=a*B+q*a+(a+1)*j ∧ x.2=(B-1)+q*B := by
  constructor
  · intro e
    let q := blocks a B x
    let t := total x-q*(a+B)
    let v := x.2-q*B
    have s : Split a B x q t v := split_at h x
    rw [s.score h,high h b s.bound] at e
    obtain ⟨p,j,r⟩ := e
    have w := s.size
    rw [total,Nat.mul_add] at w
    rw [Nat.add_mul a 1 B] at r
    have z := s.blue
    exact ⟨q,j,by omega,by omega⟩
  · rintro ⟨q,j,u,w⟩
    let t := (a+1)*B+(a+1)*j-1
    have p : t+1=(a+1)*B+(a+1)*j := by
      unfold t
      have z := Nat.mul_le_mul_right B (show 1≤a+1 by omega)
      omega
    have v : Split a B x q t (B-1) := by
      rw [Nat.add_mul a 1 B] at p
      exact ⟨by rw [total,Nat.mul_add];omega,by omega,.inr (by omega)⟩
    rw [v.score h,high h b v.bound]
    exact ⟨by omega,j,p⟩

theorem eights (x : Board) : Loss 2 3 x 8 ↔
    ∃ q j : Nat,x.1=6+q*2+3*j ∧ x.2=2+q*3 := by
  have h : Valid 2 3 := ⟨by decide,by decide⟩
  rw [gold h]
  exact Iff.trans (show G 2 3 x=8 ↔ G 2 3 x+1=(2+1)*3 by omega) (extreme h (by omega) x)

end PairGame
