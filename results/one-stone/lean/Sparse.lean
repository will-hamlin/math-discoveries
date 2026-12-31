import Binary

/-! A family defeating every finite list of heap tests, and the
sparse-event lemma used for the undecidability result. -/
namespace Selective
open Many

def forced : Arena Nat where
  depth := id
  turn := fun x y => y+1=x
  down := by intro x y h; change y<x; omega
  longest := by
    intro x l
    change 0 < x at l
    exact ⟨x-1,by omega,by simp only [id]; omega⟩

theorem one_child : Binary forced := by
  intro n
  change V forced 0 n ≤ 1
  by_cases low : V forced 0 n ≤ 1
  · exact low
  have two {v : Nat} (lt : v<2) : V forced 0 (n-1) = v := by
    obtain ⟨i,y,t,m,e⟩ := found (show v<V forced 0 n by omega)
    cases m with
    | first l => omega
    | last _ h => omega
    | game l d =>
      change y+1=n at d
      rw [show n-1=y by omega]
      rw [Nat.eq_zero_of_le_zero l] at e
      exact e
  have a := two (v:=0) (by decide)
  have b := two (v:=1) (by decide)
  omega

theorem length_value (k d : Nat) : V forced k d=line k d :=
  formula one_child _ _

open scoped Classical in
noncomputable def delay (K n : Nat) : Nat := if ∃ r : Nat, n=2^r then K else K+2

theorem late (u : Nat) : u < 2^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.pow_succ]
    omega

theorem gap {q n : Nat} (l : 2^q<n) (u : n<2^q+2^q) : ¬ ∃ r : Nat, n=2^r := by
  rintro ⟨r,rfl⟩
  rcases Nat.le_total r q with h|h
  · have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  · by_cases e : r=q
    · rw [e] at l; omega
    have t := Nat.pow_le_pow_right (by decide : 0<2) (show q+1 ≤ r by omega)
    rw [Nat.pow_succ] at t
    omega

/-- Every one of the first K+1 tests is constant. The next one
distinguishes powers of two even past arbitrary starting points. -/
theorem delay_example (K : Nat) :
    (∀ k, k≤K → ∀ n, V forced k (delay K n)=V forced k K) ∧
    ¬ Periodic (fun n => V forced (K+1) (delay K n)) := by
  have h := chain (x:=K) (y:=K+2) (k:=K) one_child rfl rfl
  constructor
  · intro k l n
    rw [delay]
    split
    · rfl
    · exact (h.1 k l).symm
  · rintro ⟨m,p,l,v⟩
    let w := 2^(m+p)
    have big : m+p<w := late _
    have isPow : ∃ i : Nat, w=2^i := ⟨_,rfl⟩
    have notPow : ¬∃ i : Nat, w+p=2^i := gap (q:=m+p) (by change w<w+p; omega)
      (by change w+p<w+w; omega)
    have eq : V forced (K+1) (delay K (w+p))=V forced (K+1) (delay K w) :=
      v w (by omega)
    rw [delay,if_neg notPow,delay,if_pos isPow,h.2.1,h.2.2] at eq
    omega

/-- If the lengths grow arbitrarily large along every arithmetic
progression and have alternating parity, periodicity of the k-th
profile is equivalent to the eventual absence of lengths below k. -/
theorem sparse (d : Nat → Nat) (par : ∀ n, d n % 2 = n % 2)
    (dense : ∀ k n p, 0<p → ∃ r, k≤d (n+r*p)) (k : Nat) :
    Periodic (fun n => V forced k (d n)) ↔ ∃ m, ∀ n, m≤n → k≤d n := by
  constructor
  · rintro ⟨m,p,l,e⟩
    refine ⟨m,?_⟩
    intro n u
    obtain ⟨r,h⟩ := dense k n p l
    have q : V forced k (d (n+r*p))=V forced k (d n) :=
      repeatBy (f:=fun z => V forced k (d z)) (p:=p) e r n u
    have a : min (d (n+r*p)) k = min (d n) k := ((same one_child _ _ _).mp q).1
    omega
  · rintro ⟨m,e⟩
    refine ⟨m,2,by decide,?_⟩
    intro n l
    apply (same one_child _ _ _).mpr
    change min (d (n+2)) k=min (d n) k ∧ d (n+2)%2=d n%2
    rw [par,par]
    have := e n l
    have := e (n+2) (by omega)
    omega

end Selective
