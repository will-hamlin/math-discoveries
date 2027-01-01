import Height
namespace Heights
set_option maxHeartbeats 2000000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C)

def Box (k : Nat) (x : Board ι) := ∀ i,x i≤k*s.w i
def clip (k : Nat) (x : Board ι) : Board ι := fun i => min (x i) (k*s.w i)

theorem inside (k : Nat) (x : Board ι) : Box s k (clip s k x) := by
  intro i;unfold clip;omega

theorem clipped (k : Nat) (x : Board ι) (l : H s x≤k) :
    H s (clip s k x)=H s x := by
  obtain ⟨a,i,b⟩ := rank s x
  apply height_eq
  constructor
  · intro j
    have := a j
    have := Nat.mul_le_mul_right (s.w j) l
    unfold clip;omega
  · exact ⟨i,by unfold clip;omega⟩

theorem zero {x : Board ι} : H s x=0 ↔ ∃ i,x i<s.w i := by
  constructor
  · intro h
    obtain ⟨i,j⟩ := (rank s x).2
    rw [h] at j;exact ⟨i,by omega⟩
  · rintro ⟨i,h⟩
    exact height_eq s ⟨by intro j;simp, i,by omega⟩

theorem limit {k : Nat} {x : Board ι} (p : Box s k x) : H s x≤k := by
  have a := (rank s x).1 s.first
  have b := p s.first
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans a b) (s.pos s.first)

theorem closed {k : Nat} {x y : Board ι} (p : Box s k x) (m : Move s S x y) :
    Box s k y := by
  obtain ⟨u,_,g⟩ := m
  intro i;have := g i;have := p i;omega

theorem short {x y : Board ι} (m : Move s S x y) (e : H s y=0) : H s x≤C := by
  obtain ⟨i,j⟩ := (zero s).mp e
  obtain ⟨u,b,g⟩ := m
  have t := S.bounded _ b i
  have w := (rank s x).1 i
  have k := g i
  by_cases h : H s x≤C
  · exact h
  have v := Nat.mul_le_mul_right (s.w i) (show C+1≤H s x by omega)
  rw [Nat.succ_mul] at v
  omega

/-- The single move test at height zero is unchanged on clipping. -/
theorem lift_zero (x : Board ι) :
    (∃ y,Move s S (clip s (C+1) x) y ∧ H s y=0) ↔
      ∃ y,Move s S x y ∧ H s y=0 := by
  constructor
  · rintro ⟨y,⟨u,b,g⟩,h⟩
    obtain ⟨i,l⟩ := (zero s).mp h
    refine ⟨fun j => x j-u j,⟨u,b,?_⟩,(zero s).mpr ⟨i,?_⟩⟩
    · intro j
      have z := g j;unfold clip at z;try dsimp
      all_goals omega
    · have z := g i
      have := S.bounded _ b i
      unfold clip at z;rw [Nat.succ_mul] at z;try dsimp
      all_goals omega
  · rintro ⟨y,⟨u,b,g⟩,h⟩
    obtain ⟨i,l⟩ := (zero s).mp h
    refine ⟨fun j => clip s (C+1) x j-u j,⟨u,b,?_⟩,(zero s).mpr ⟨i,?_⟩⟩
    · intro j
      have := g j;have := S.bounded _ b j
      simp only [clip,Nat.succ_mul];omega
    · have := g i;simp only [clip];omega

variable {P : Board ι → Prop} {d : Nat}
def Check (P : Board ι → Prop) (d k : Nat) :=
  ∀ x,Box s k x → (P x ↔ d ∣ H s x)

theorem barrier (h : Outcome s S P) (test : Check s P d (C+1)) {x y : Board ι}
    (m : Move s S x y) (e : H s y=0) : ¬d ∣ H s x := by
  intro v
  have a := short s S m e
  obtain ⟨z,g,t⟩ := (lift_zero s S x).mpr ⟨y,m,e⟩
  have w := inside s (C+1) x
  have p := (test _ w).mpr (by rw [clipped s _ _ (by omega)];exact v)
  exact (h _).mp p _ g ((test z (closed s S w g)).mpr (by rw [t];exact Nat.dvd_zero _))

theorem base_case (h : Outcome s S P) (test : Check s P d (C+1)) (x : Board ι)
    (a : 0<H s x) (b : H s x<d) (l : H s x≤C+1) : ∃ y,Move s S x y ∧ H s y=0 := by
  have w := inside s (C+1) x
  have z := clipped s (C+1) x l
  have f : ¬P (clip s (C+1) x) := by
    intro g
    have j := (test _ w).mp g;rw [z] at j
    have := Nat.le_of_dvd a j;omega
  apply (lift_zero s S x).mp
  apply Classical.byContradiction;intro q
  apply f;apply (h _).mpr
  intro y m u
  have j := (test y (closed s S w m)).mp u
  have := monotone s S m
  by_cases y0 : 0<H s y
  · have := Nat.le_of_dvd y0 j;omega
  exact q ⟨y,m,by omega⟩

theorem cap_bound (h : Outcome s S P) (test : Check s P d (C+1)) : d≤C+1 := by
  by_cases l : d≤C+1
  · exact l
  let x := add s (fun _ => 0) (C+1)
  have e : H s x=C+1 := by
    unfold x
    rw [raised,(zero s).mpr ⟨s.first,s.pos s.first⟩,Nat.zero_add]
  obtain ⟨y,m,b⟩ := base_case s S h test x (by omega) (by omega) (by omega)
  have := short s S m b
  omega

end Heights
