import Dial
namespace Heights.Dial
set_option maxHeartbeats 2300000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C)

/-- Each amount in each coordinate is necessary, even if we ask
only for agreement on losing boards. -/
theorem necessary (I : Cover ι)
    (cap : ∀ u,S.allowed u → ∀ i,u i<s.w i)
    (same : ∀ x,Loss s S I x ↔ V s x=0)
    (i : ι) (j : Nat) (a : 0<j) (b : j<s.w i) :
    ∃ u,S.allowed u ∧ u i=j := by
  classical
  let x : Board ι := fun h => if h=i then j else s.w h
  have w : x i=j := if_pos rfl
  have t : H s x=0 := (zero s).mpr ⟨i,w ▸ b⟩
  have pos : ∀ h,0<x h := by
    intro h;unfold x;split
    · exact a
    · exact s.pos h
  have p : ¬Loss s S I x := by
    intro g
    obtain ⟨r,v⟩ := hit s x
    rw [t,(same _).mp g] at v
    have := pos r;omega
  apply Classical.byContradiction;intro n
  apply p
  rw [Loss]
  intro y m q
  have l := monotone s S m
  obtain ⟨u,f,g⟩ := m
  obtain ⟨r,v⟩ := hit s y
  rw [show H s y=0 by omega,(same _).mp q] at v
  have e := g r
  by_cases z : r=i
  · subst r;exact n ⟨u,f,by omega⟩
  have h : x r=s.w r := if_neg z
  have := cap u f r
  omega

theorem cap_value (x : Board ι) (k : Nat) (w : ∀ i,s.w i≤k+1) : V s x≤k := by
  obtain ⟨i,b⟩ := (rank s x).2
  rw [Nat.succ_mul] at b
  have := low s x i
  have := w i;omega

theorem attains (i : ι) (j : Nat) (l : j<s.w i) (x : Board ι) (a : x i=j)
    (b : ∀ r,j≤x r) : V s x=j := by
  have t : H s x=0 := (zero s).mpr ⟨i,by omega⟩
  have u := low s x i
  obtain ⟨k,g⟩ := hit s x
  have := b k
  rw [t] at u g;omega

/-- A concrete game with unequal caps. -/
def demo : Scale Bool := ⟨fun i => if i then 10 else 11,by intro i;cases i <;> decide,false⟩

def simple : Rules demo 1 where
  allowed u := ∃ t,0<t ∧ u=turn demo t
  bounded := by
    rintro u ⟨t,p,rfl⟩ i
    simp only [turn,Nat.one_mul];omega
  nonzero := by
    rintro u ⟨t,p,rfl⟩
    exact ⟨false,by simp [turn,demo];omega⟩

theorem example_family : Family demo simple := by
  constructor
  · intro i;cases i <;> decide
  · rintro u ⟨t,p,rfl⟩ i
    cases i <;> simp [turn,demo] <;> omega
  · exact fun t p => ⟨t,p,rfl⟩

def full : Rules demo 1 where
  allowed u := ∀ i,0<u i ∧ u i<demo.w i
  bounded := by intro u g i;have := g i;omega
  nonzero := by intro u g;exact ⟨false,(g false).1⟩

theorem full_family : Family demo full := by
  exact ⟨example_family.caps,fun _ g => g,
    fun t p => example_family.positive _ (example_family.includeAll t p)⟩

theorem ten_or_ninety (I : Cover Bool) (x : Board Bool) :
    Loss demo simple I x ↔ Loss demo full I x := by
  rw [outcome demo simple example_family,outcome demo full full_family]

end Heights.Dial
