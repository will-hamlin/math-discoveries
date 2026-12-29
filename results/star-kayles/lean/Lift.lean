import Play

/-! A finite periodicity test. A long cut leaves at least one long
piece. Use only the path's own cutoff on the detached side. -/
namespace StarKayles

variable {g : Row} {k s m a p n : Nat}

def Repeat (g : Row) (s a p : Nat) := ∀ i, a ≤ i → g s (i+p)=g s i

theorem same_choices
    (rows : ∀ r, r≤k → Repeat g r m p) (paths : Repeat g 0 a p)
    (hs : s≤k) (hn : m+a+p+2≤n) (z : Nat) :
    accepts g s (n+p) z ↔ accepts g s n z := by
  constructor
  · rintro (⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩)
    · exact .inl ⟨r,h,(rows r (by omega) n (by omega)).symm.trans e⟩
    · refine .inr (.inl ⟨r,j-p,h,by omega,?_⟩)
      rw [←paths (j-p) (by omega),show j-p+p=j by omega]
      exact e
    · right
      right
      by_cases u : m+p≤i
      · refine ⟨i-p,j,d,h,by omega,?_⟩
        rw [←rows s hs (i-p) (by omega),show i-p+p=i by omega]
        exact e
      · refine ⟨i,j-p,d,h,by omega,?_⟩
        rw [←paths (j-p) (by omega),show j-p+p=j by omega]
        exact e
  · rintro (⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩)
    · exact .inl ⟨r,h,(rows r (by omega) n (by omega)).trans e⟩
    · refine .inr (.inl ⟨r,j+p,h,by omega,?_⟩)
      rw [paths j (by omega)]
      exact e
    · right
      right
      by_cases u : m≤i
      · refine ⟨i+p,j,d,h,by omega,?_⟩
        rw [rows s hs i u]
        exact e
      · refine ⟨i,j+p,d,h,by omega,?_⟩
        rw [paths j (by omega)]
        exact e

theorem center (base : ∀ r, g r 0=r) (s : Nat) :
    Mex (accepts g s 0) (g s 0) := by
  constructor
  · rintro (⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩)
    · rw [base,base] at e
      omega
    · omega
    · omega
  · intro z h
    rw [base] at h
    exact .inl ⟨z,h,base z⟩

theorem lift (pos : 0<p) (base : ∀ r, g r 0=r)
    (rows : ∀ r, r≤k → Repeat g r m p) (paths : Repeat g 0 a p)
    (check : ∀ r, r≤k → ∀ i, 0<i → i<m+a+2*p+2 → Mex (accepts g r i) (g r i)) :
    Correct g k := by
  intro s n hs
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      exact center base s
    have sk : s≤k := by omega
    by_cases short : n<m+a+2*p+2
    · exact check s sk n (by omega) short
    obtain ⟨i,rfl⟩ : ∃ i, n=i+p := ⟨n-p,by omega⟩
    have c := ih i (by omega) (.inl sk)
    have eq := funext (fun z => propext (same_choices rows paths sk
      (by omega : m+a+p+2≤i) z))
    rw [eq, rows s sk i (by omega)]
    exact c

end StarKayles
