import Few
namespace Heights.Dial
set_option maxHeartbeats 2500000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C)

def Growing (p : ι) := ∀ u,S.allowed u → ∀ i j,0<j → j<u i →
    ∃ v,S.allowed v ∧ v p<u p ∧ v i=j

def Covers := ∀ i j,0<j → j<s.w i → ∃ u,S.allowed u ∧ u i=j

def Inside := ∀ u,S.allowed u → ∀ i,0<u i ∧ u i<s.w i

theorem separate_inside (h : Inside s S) {x y : Board ι} (m : Move s S x y) :
    V s x≠V s y := by
  have l := monotone s S m
  obtain ⟨u,a,g⟩ := m
  rcases Nat.eq_or_lt_of_le l with e|e
  · obtain ⟨i,b⟩ := hit s x
    have := low s y i;have := h _ a i;have := g i
    rw [← e] at b;omega
  · obtain ⟨i,b⟩ := hit s y
    have := low s x i;have := h _ a i;have := g i
    have j := Nat.mul_le_mul_right (s.w i) (show H s y+1≤H s x by omega)
    rw [Nat.succ_mul] at j;omega

theorem growth_needed (I : Cover ι) (p : ι) (bounds : Inside s S)
    (inj : ∀ u v,S.allowed u → S.allowed v → u p=v p → u=v)
    (same : ∀ x,Loss s S I x ↔ V s x=0) : Growing s S p := by
  classical
  intro u hu i j l b
  have row := bounds u hu p
  have col := bounds u hu i
  by_cases ip : i=p
  · subst i
    obtain ⟨v,w,g⟩ := necessary s S I (fun y m r => (bounds y m r).2) same p j l (by omega)
    exact ⟨v,w,by omega,g⟩
  let x : Board ι := fun r => if r=p then u p else if r=i then j else s.w r
  have t : x p=u p := by simp [x]
  have e : x i=j := by simp [x,ip]
  have a : H s x=0 := (zero s).mpr ⟨p,by omega⟩
  have f : ¬Loss s S I x := by
    intro h
    obtain ⟨z,w⟩ := hit s x
    rw [a,(same _).mp h] at w
    have y : 0<x z := by unfold x;have := s.pos z;split <;> first | omega | split <;> omega
    omega
  apply Classical.byContradiction;intro n
  apply f;rw [Loss]
  intro y m g
  have r := monotone s S m
  obtain ⟨v,h,k⟩ := m
  have t0 := k p
  have e0 := k i
  have d : v p<u p := by
    by_cases d : v p=u p
    · have := inj v u h hu d;subst v;omega
    omega
  obtain ⟨z,w⟩ := hit s y
  rw [show H s y=0 by omega,(same _).mp g] at w
  by_cases zp : z=p
  · subst z;omega
  by_cases zi : z=i
  · subst z;exact n ⟨v,h,d,by omega⟩
  have z0 : x z=s.w z := by simp [x,zp,zi]
  have := bounds v h z;have := k z;omega

theorem growth_reach (p : ι) (covers : Covers s S) (growth : Growing s S p)
    (x : Board ι) (j : Nat) (l : j<V s x) :
    ∃ y,Move s S x y ∧ V s y=j := by
  let excess (i : ι) := x i-(H s x*s.w i+j)
  have pos (i : ι) : 0<excess i := by have := low s x i;unfold excess;omega
  obtain ⟨a,b⟩ := (rank s x).2
  rw [Nat.succ_mul] at b
  obtain ⟨u,f,e⟩ := covers a (excess a) (pos a) (by unfold excess;have := s.pos a;omega)
  let Q (n : Nat) := ∃ v,S.allowed v ∧ v p=n ∧ ∃ i,v i=excess i
  obtain ⟨n,⟨v,g,w,k,t⟩,r⟩ := least Q (u p) ⟨u,f,rfl,a,e⟩
  have z (i : ι) : H s x*s.w i+j+v i≤x i := by
    have y := low s x i
    by_cases c : excess i<v i
    · obtain ⟨o,h,d,q⟩ := growth v g i _ (pos i) c
      have := r _ ⟨o,h,rfl,i,q⟩;omega
    unfold excess at c;omega
  let y : Board ι := fun i => x i-v i
  have m : Move s S x y := by
    refine ⟨v,g,?_⟩
    intro i;have := z i;unfold y;omega
  have h : H s y=H s x := by
    refine Nat.le_antisymm (monotone s S m) (compare s ?_ (rank s y) (fun _ => Nat.le_refl _))
    intro i;have := z i;unfold y;omega
  obtain ⟨i,o⟩ := hit s y
  have c := low s y k
  have := z i
  have := z k
  rw [h] at o c
  unfold excess at t
  unfold y at o c
  exact ⟨y,m,by unfold y;omega⟩

theorem characterization (I : Cover ι) (p : ι) (bounds : Inside s S)
    (inj : ∀ u v,S.allowed u → S.allowed v → u p=v p → u=v) :
    (∀ x,Loss s S I x ↔ V s x=0) ↔ Covers s S ∧ Growing s S p := by
  constructor
  · intro h
    exact ⟨necessary s S I (fun y m r => (bounds y m r).2) h,growth_needed s S I p bounds inj h⟩
  · rintro ⟨w,g⟩
    apply zero_label s S I
    exact ⟨fun _ _ m => separate_inside s S bounds m,growth_reach s S p w g⟩

end Heights.Dial
