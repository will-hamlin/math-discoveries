import Game
namespace Lines
set_option maxHeartbeats 1600000

/-! Every rational line of positive slope has the form q*y+a=p*x+b,
where p and q are positive and a,b are nonnegative integers. A shift
by (T,L) stays on the line exactly when q*L=p*T. -/
def Repeats (S : Rules) (p q a b N T L : Nat) : Prop :=
  0<T ∧ q*L=p*T ∧ ∀ x y : Nat, N≤x → q*y+a=p*x+b →
    (P S (x,y) ↔ P S (x+T,y+L))

def Eventually (S : Rules) := ∀ p q a b : Nat, 0<p → 0<q →
  ∃ N T L : Nat, Repeats S p q a b N T L

def UniformStarts (S : Rules) := ∃ N : Nat,∀ p q a b : Nat, 0<p → 0<q →
  ∃ T L : Nat, Repeats S p q a b N T L

def Strong (S : Rules) := ∃ A B : Nat,∀ p q a b : Nat, 0<p → 0<q →
  ∃ N T L : Nat, N≤A ∧ T≤B ∧ Repeats S p q a b N T L

theorem starts {S : Rules} (h : Strong S) : UniformStarts S := by
  obtain ⟨A,B,g⟩ := h
  refine ⟨A,?_⟩
  intro p q a b u v
  obtain ⟨N,T,L,h,_,w,s,y⟩ := g p q a b u v
  exact ⟨T,L,w,s,fun x j n => y x j (by omega)⟩

theorem region (p q a b x y : Nat) (hq : 0<q) (e : q*y+a=p*x+b)
    (n : a+b≤x) : (p<2*q → y≤2*x) ∧ (2*q<p → 2*x≤y) := by
  have u : q*(2*x)=2*q*x := by rw [← Nat.mul_assoc,Nat.mul_comm q 2]
  constructor
  · intro l
    have t := Nat.mul_le_mul_right x (show p+1≤2*q by omega)
    rw [Nat.add_mul] at t
    exact Nat.le_of_mul_le_mul_left (show q*y≤q*(2*x) by omega) hq
  · intro l
    have t := Nat.mul_le_mul_right x (show 2*q+1≤p by omega)
    rw [Nat.add_mul] at t
    exact Nat.le_of_mul_le_mul_left (show q*(2*x)≤q*y by omega) hq

theorem on_lines {k : Nat} {S : Rules} (f : Family k S) (p q a b : Nat)
    (_hp : 0<p) (hq : 0<q) :
    Repeats S p q a b (a+b) ((k+1)*(2*q)) (2*((k+1)*p)) := by
  refine ⟨Nat.mul_pos (by omega) (by omega),?_,?_⟩
  · simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  intro x y n e
  have u := region p q a b x y hq e n
  rw [result f,result f]
  have l : (k+1) ∣ ((k+1)*(2*q)) := Nat.dvd_mul_right _ _
  have m : (k+1) ∣ ((k+1)*p) := Nat.dvd_mul_right _ _
  rcases (show p<2*q ∨ p=2*q ∨ 2*q<p by omega) with z|z|z
  · have v := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt z)
    have h : H (x+(k+1)*(2*q),y+2*((k+1)*p))=H (x,y)+(k+1)*p := by
      have := u.1 z;simp only [H];omega
    rw [h];exact Nat.dvd_add_iff_left m
  · subst p
    have h : H (x+(k+1)*(2*q),y+2*((k+1)*(2*q)))=H (x,y)+(k+1)*(2*q) := by
      simp only [H];omega
    rw [h];exact Nat.dvd_add_iff_left l
  · have v := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt z)
    have h : H (x+(k+1)*(2*q),y+2*((k+1)*p))=H (x,y)+(k+1)*(2*q) := by
      have := u.2 z;simp only [H];omega
    rw [h];exact Nat.dvd_add_iff_left l

theorem eventual {k : Nat} {S : Rules} (f : Family k S) : Eventually S := by
  intro p q a b hp hq
  exact ⟨_,_,_,on_lines f p q a b hp hq⟩

/-- If one measures the period in horizontal units rather than primitive
lattice steps, even the condition on lattice points precludes a uniform
period bound. Our counterexample to UniformStarts does not use this. -/
theorem denominator (S : Rules) : ¬ Strong S := by
  rintro ⟨A,B,g⟩
  obtain ⟨N,T,L,_,l,t,w,_⟩ := g 1 (B+1) 0 0 (by omega) (by omega)
  have e : B+1 ∣ T := ⟨L,by rw [Nat.one_mul] at w;exact w.symm⟩
  have := Nat.le_of_dvd t e;omega

end Lines
