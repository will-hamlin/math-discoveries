import Periodicity
namespace Lines
set_option maxHeartbeats 2300000

def Diag (S : Rules) (m N T : Nat) := 0<T ∧
  ∀ x : Nat,N≤x → (P S (x,x+m) ↔ P S (x+T,x+T+m))

theorem necessary_period {k m N T : Nat} {S : Rules} (f : Family k S)
    (g : Diag S m N T) : 2*(k+1) ∣ T := by
  let u := (k+1)*(N+m)-m
  have c := Nat.mul_le_mul_right (N+m) (show 1≤k+1 by omega)
  have n : N≤u := by unfold u;omega
  let x := m+2*u
  have e : k+1 ∣ m+u := ⟨N+m,by unfold u;omega⟩
  have l (j : Nat) (q : j≤1) : k+1 ∣ (j+T)/2 := by
    have p := g.2 (x+j) (by unfold x;omega)
    rw [result f,result f] at p
    have first : H (x+j,x+j+m)=m+u := by unfold x;simp only [H];omega
    have last : H (x+j+T,x+j+T+m)=m+u+(j+T)/2 := by unfold x;simp only [H];omega
    rw [first,last] at p
    exact (Nat.dvd_add_iff_right e).mpr (p.mp e)
  have a0 := l 0 (by omega)
  have a1 := l 1 (by omega)
  rw [Nat.zero_add] at a0
  have eq : (1+T)/2=T/2 := by
    by_cases q : (1+T)/2=T/2
    · exact q
    have := f.pos
    exact False.elim (separate a1 a0 (by omega) (by omega))
  obtain ⟨t,ht⟩ := a0
  exact ⟨t,by rw [Nat.mul_assoc];omega⟩

theorem necessary_start {k m N T : Nat} {S : Rules} (f : Family k S)
    (a : k+1 ∣ m) (g : Diag S m N T) : m<N+(k+1) := by
  have v := necessary_period f g
  have z := Nat.le_of_dvd g.1 v
  have hk := f.pos
  apply Classical.byContradiction;intro n
  let x := m-(k+1)
  have d : x+(k+1)=m ∧ N≤x := by unfold x;omega
  have v0 : k+1 ∣ x := Nat.dvd_sub a (Nat.dvd_refl _)
  have w := g.2 x d.2
  have u := g.2 m (by omega)
  rw [result f,result f] at w u
  have q : H (x,x+m)=x := by simp only [H];omega
  have t : H (m,m+m)=m := by simp only [H];omega
  rw [q] at w;rw [t] at u
  exact separate (u.mp a) (w.mp v0) (by simp only [H];omega) (by simp only [H];omega)

theorem basic_period {k m N : Nat} {S : Rules} (f : Family k S)
    (a : k+1 ∣ m) (n : m<N+(k+1)) : Diag S m N (2*(k+1)) := by
  refine ⟨by omega,?_⟩
  intro x b
  rw [result f,result f]
  by_cases v : m≤x
  · have q : H (x+2*(k+1),x+2*(k+1)+m) = H (x,x+m)+(k+1) := by simp only [H];omega
    rw [q];exact Nat.dvd_add_iff_left (Nat.dvd_refl _)
  · constructor
    · intro h;exact False.elim (separate a h (by simp only [H];omega)
        (by simp only [H];omega))
    · intro h;exact False.elim (separate h a (by simp only [H];omega)
        (by simp only [H];omega))

theorem multiples {S : Rules} {m N T : Nat} (g : Diag S m N T) (j : Nat)
    (p : 0<j) : Diag S m N (T*j) := by
  refine ⟨Nat.mul_pos g.1 p,?_⟩
  clear p
  intro x n
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (g.2 (x+T*i) (by omega))

/-- Exact eventual periods and starting indices. Here m is a nonnegative
multiple of k+1 and the line has equation y=x+m. -/
theorem diagonal {k m N T : Nat} {S : Rules} (f : Family k S) (a : k+1 ∣ m) :
    Diag S m N T ↔ 0<T ∧ 2*(k+1) ∣ T ∧ m<N+(k+1) := by
  constructor
  · intro h;exact ⟨h.1,necessary_period f h,necessary_start f a h⟩
  · rintro ⟨l,⟨j,rfl⟩,g⟩
    have q : j≠0 := by intro e;rw [e,Nat.mul_zero] at l;omega
    exact multiples (basic_period f a g) j (by omega)

theorem late {k : Nat} {S : Rules} (f : Family k S) (N : Nat) :
    ∃ m : Nat, (∃ L, Diag S m L (2*(k+1))) ∧ ∀ T,¬Diag S m N T := by
  let m := (k+1)*(N+1)
  have a : k+1 ∣ m := Nat.dvd_mul_right _ _
  refine ⟨m,⟨m,basic_period f a (by omega)⟩,?_⟩
  intro T g
  have j := necessary_start f a g
  have q := Nat.mul_le_mul_right N (show 1≤k+1 by omega)
  unfold m at j
  rw [Nat.mul_succ] at j
  omega

theorem no_start {k : Nat} {S : Rules} (f : Family k S) : ¬ UniformStarts S := by
  rintro ⟨N,g⟩
  obtain ⟨m,_,v⟩ := late f N
  obtain ⟨T,L,p,u,q⟩ := g 1 1 0 m (by decide) (by decide)
  have t : L=T := by omega
  subst L
  apply v T
  refine ⟨p,?_⟩
  intro x h
  have w := q x (x+m) h (by omega)
  rw [show x+m+T=x+T+m by omega] at w;exact w

theorem problem58 : ∃ S : Rules,Eventually S ∧ ¬ UniformStarts S ∧ ¬ Strong S :=
  ⟨[(1,2)],eventual single,no_start single,fun h => no_start single (starts h)⟩

theorem three_moves : Eventually three ∧ ¬ UniformStarts three ∧ ¬ Strong three :=
  ⟨eventual branching,no_start branching,fun h => no_start branching (starts h)⟩

theorem million (N T : Nat) :
    Diag [(1,2)] 1000000 N T ↔ 0<T ∧ 4 ∣ T ∧ 999999≤N := by
  rw [diagonal single (by decide)]
  omega

end Lines
