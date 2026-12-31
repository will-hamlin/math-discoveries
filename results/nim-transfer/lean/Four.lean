import Window

/-! Three adjacent heaps and an independent fourth heap.
G uses the order (middle, end, other end). -/
namespace Auxiliary

variable {a b c d i j z k M T : Nat}

theorem symmetry (a b c : Nat) : G a b c = G a c b := by
  induction e : a+b+c using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
    by_cases l : G a c b < G a b c
    · obtain ⟨i,j,z,m,p⟩ := hit l
      unfold Move at m
      rw [ih (i+j+z) (by omega) i j z rfl] at p
      exact False.elim (missed (show Move a c b i z j by unfold Move; omega) p)
    by_cases r : G a b c < G a c b
    · obtain ⟨i,j,z,m,p⟩ := hit r
      unfold Move at m
      rw [ih (i+j+z) (by omega) i j z rfl] at p
      exact False.elim (missed (show Move a b c i z j by unfold Move; omega) p)
    omega

theorem cost_le (b : Nat) : cost b ≤ b := by
  by_cases e : b=0
  · simp [cost,e]
  rw [cost,if_neg e,Nat.pow_succ]
  have := Nat.log2_self_le e
  omega

theorem cap (h : cost b ≤ a) (c : Nat) : G a b c = a+b+c := by
  by_cases e : b=0
  · simp [e,side]
  let L := max b c
  have u : b≤L := Nat.le_max_left _ _
  have w : L≠0 := by omega
  have p : b < 2^(L.log2+1) := Nat.lt_of_le_of_lt u Nat.lt_log2_self
  have q : threshold L b ≤ a := by
    rw [threshold,if_neg w,Nat.mod_eq_of_lt p]
    exact h
  rw [symmetry,(sharp a L b).mpr q c (Nat.le_max_right _ _)]
  omega

theorem band (a b c : Nat) : a+c ≤ G a b c+b ∧ G a b c ≤ a+c+b := by
  have lo := top 0 b (b ^^^ c)
  rw [plain,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at lo
  have := base a b c
  have := top a b c
  omega

/-- A full stretch immediately before an aligned boundary forces
the entire remaining row. -/
theorem full_tail (pow : M=2^k) (align : M∣T) (small : b<M)
    (far : a+b ≤ T)
    (seed : ∀ c, T ≤ c+(a+b) → c<T → G a b c = a+b+c)
    (now : T ≤ c) : G a b c = a+b+c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    have bot := below pow align small (show T≤c+a by omega)
    have := top a b c
    by_cases u : G a b c < a+b+c
    · let t := G a b c - (a+b)
      have sm : t < c := by unfold t; omega
      have high : T ≤ t+(a+b) := by unfold t; omega
      have v : G a b t = a+b+t := by
        by_cases p : t<T
        · exact seed t high p
        · exact ih t sm (by omega)
      have z : G a b t = G a b c := by rw [v]; unfold t; omega
      exact False.elim (missed (show Move a b c a b t by unfold Move; omega) z)
    omega

/-- SetNim with maximal move supports {left,middle},
{middle,right}, {independent}, in this argument order. -/
def SN (b a c d j i z q : Nat) :=
  (Move a b c i j z ∧ q=d) ∨ (j=b ∧ i=a ∧ z=c ∧ q<d)

theorem decreases {q : Nat} (h : SN b a c d j i z q) :
    i+j+z+q < a+b+c+d := by unfold SN Move at h; omega

def Loss (b a c d : Nat) : Prop :=
  ∀ j i z q, SN b a c d j i z q → ¬ Loss j i z q
termination_by a+b+c+d
decreasing_by exact decreases (by assumption)

theorem criterion (b a c d : Nat) : Loss b a c d ↔ G a b c=d := by
  induction eq : a+b+c+d using Nat.strongRecOn generalizing b a c d with
  | ind n ih =>
    have prev {j i z q} (m : SN b a c d j i z q) : Loss j i z q ↔ G i j z=q :=
      ih _ (eq ▸ decreases m) j i z q rfl
    rw [Loss]
    constructor
    · intro h
      by_cases low : G a b c < d
      · have m : SN b a c d b a c (G a b c) := .inr ⟨rfl,rfl,rfl,low⟩
        exact False.elim (h _ _ _ _ m ((prev m).mpr rfl))
      by_cases high : d<G a b c
      · obtain ⟨i,j,z,w,p⟩ := hit high
        have m : SN b a c d j i z d := .inl ⟨w,rfl⟩
        exact False.elim (h _ _ _ _ m ((prev m).mpr p))
      omega
    · intro same j i z q m p
      have t := (prev m).mp p
      rcases m with ⟨w,v⟩|⟨rfl,rfl,rfl,v⟩
      · exact missed w (by omega)
      · omega

/-- All winning moves. The first two searches have windows of width
at most 2b+1. The last part is a whole diagonal, requiring no G calls. -/
def Wins (b a c d j i z q : Nat) :=
  (j=b ∧ i=a ∧ z=c ∧ q<d ∧ q=G a b c) ∨
  (q=d ∧ j<b ∧ z=c ∧ i≤a ∧ i+c≤d+j ∧ d≤i+c+j ∧ G i j c=d) ∨
  (q=d ∧ j=b ∧ z≤c ∧ i≤a ∧ i+z<a+c ∧
    ((i<cost b ∧ i+z≤d+b ∧ d≤i+z+b ∧ G i b z=d) ∨
     (cost b≤i ∧ i+b+z=d)))

theorem wins_iff (b a c d j i z q : Nat) :
    (SN b a c d j i z q ∧ Loss j i z q) ↔ Wins b a c d j i z q := by
  rw [criterion]
  unfold Wins SN Move
  constructor
  · rintro ⟨m,t⟩
    rcases m with ⟨u,rfl⟩|⟨rfl,rfl,rfl,h⟩
    · have band' := band i j z
      by_cases same : j=b
      · subst j
        right
        right
        refine ⟨rfl,rfl,by omega,by omega,by omega,?_⟩
        by_cases v : i<cost b
        · left; omega
        · have cst := cap (by omega : cost b≤i) z
          right; omega
      · have e : z=c := by omega
        subst z
        exact .inr (.inl ⟨rfl,by omega,rfl,by omega,by omega,by omega,t⟩)
    · exact .inl ⟨rfl,rfl,rfl,h,t.symm⟩
  · rintro (⟨rfl,rfl,rfl,h,t⟩|⟨rfl,u,rfl,v,_,_,t⟩|⟨rfl,rfl,u,v,w,h⟩)
    · exact ⟨.inr ⟨rfl,rfl,rfl,h⟩,t.symm⟩
    · exact ⟨.inl ⟨by omega,rfl⟩,t⟩
    · refine ⟨.inl ⟨by omega,rfl⟩,?_⟩
      rcases h with ⟨_,_,_,t⟩|⟨e,t⟩
      · exact t
      · exact (cap e _).trans t

end Auxiliary
