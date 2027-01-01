import Whole
namespace Heights.Dial
set_option maxHeartbeats 2500000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C)

def units : Scale ι := ⟨fun _ => 1,fun _ => by decide,s.first⟩

def turn (t : Nat) : Board ι := fun i => min t (s.w i-1)

structure Family : Prop where
  caps : ∀ i,2≤s.w i
  positive : ∀ u,S.allowed u → ∀ i,0<u i ∧ u i<s.w i
  includeAll : ∀ t,0<t → S.allowed (turn s t)

noncomputable def V (x : Board ι) := H (units s) (peel s x (H s x))

theorem low (x : Board ι) (i : ι) : H s x*s.w i+V s x≤x i := by
  have a := (rank s x).1 i
  have b := (rank (units s) (peel s x (H s x))).1 i
  change V s x*1≤x i-H s x*s.w i at b
  omega

theorem hit (x : Board ι) : ∃ i,H s x*s.w i+V s x=x i := by
  obtain ⟨i,g⟩ := (rank (units s) (peel s x (H s x))).2
  change x i-H s x*s.w i<(V s x+1)*1 at g
  have := low s x i
  exact ⟨i,by omega⟩

theorem separate (h : Family s S) {x y : Board ι} (m : Move s S x y) :
    V s x≠V s y := by
  have l := monotone s S m
  obtain ⟨u,a,g⟩ := m
  rcases Nat.eq_or_lt_of_le l with e|e
  · obtain ⟨i,b⟩ := hit s x
    have := low s y i;have := h.positive _ a i;have := g i
    rw [← e] at b;omega
  · obtain ⟨i,b⟩ := hit s y
    have := low s x i;have := h.positive _ a i;have := g i
    have j := Nat.mul_le_mul_right (s.w i) (show H s y+1≤H s x by omega)
    rw [Nat.succ_mul] at j;omega

theorem least (p : Nat → Prop) (m : Nat) (e : p m) :
    ∃ t,p t ∧ ∀ k,p k → t≤k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases w : ∃ j,j<m ∧ p j
    · obtain ⟨j,l,a⟩ := w;exact ih j l a
    exact ⟨m,e,fun k h => Nat.le_of_not_lt (fun l => w ⟨k,l,h⟩)⟩

/-- The smallest residual excess that fits its own cap. -/
theorem select (x : Board ι) (j : Nat) (l : j<V s x) :
    ∃ t,0<t ∧ (∀ i,H s x*s.w i+j+turn s t i≤x i) ∧
                  ∃ i,H s x*s.w i+j+turn s t i=x i := by
  let excess (i : ι) := x i-(H s x*s.w i+j)
  let p (m : Nat) := ∃ i,excess i=m ∧ m<s.w i
  obtain ⟨i,b⟩ := (rank s x).2
  rw [Nat.succ_mul] at b
  have v : p (excess i) := ⟨i,rfl,by unfold excess;have := s.pos i;omega⟩
  obtain ⟨t,⟨a,q,f⟩,w⟩ := least p _ v
  have r := low s x a
  unfold excess at q
  refine ⟨t,by omega,?_,a,by unfold turn;omega⟩
  intro k
  have y := low s x k
  by_cases m : excess k<s.w k
  · have z := w _ ⟨k,rfl,m⟩
    unfold excess at z;unfold turn;omega
  unfold excess at m;unfold turn;omega

theorem reach (h : Family s S) (x : Board ι) (j : Nat) (l : j<V s x) :
    ∃ y,Move s S x y ∧ V s y=j := by
  obtain ⟨t,g,z,a,e⟩ := select s x j l
  let y : Board ι := fun i => x i-turn s t i
  have m : Move s S x y := by
    refine ⟨_,h.includeAll t g,?_⟩
    intro i;have := z i;unfold y;omega
  have b : H s y=H s x := by
    refine Nat.le_antisymm (monotone s S m) (compare s ?_ (rank s y) (fun _ => Nat.le_refl _))
    intro i;have := z i;unfold y;omega
  obtain ⟨i,v⟩ := hit s y
  have p := low s y a
  rw [b] at p v
  have := z i;unfold y at p v
  exact ⟨y,m,by unfold y;omega⟩

theorem formula (h : Family s S) : Grundy s S (V s) :=
  ⟨fun _ _ m => separate s S h m,reach s S h⟩

theorem outcome (h : Family s S) (I : Cover ι) (x : Board ι) :
    Loss s S I x ↔ V s x=0 := zero_label s S I (formula s S h) x

theorem periodic (x : Board ι) (n : Nat) : V s (add s x n)=V s x := by
  have p : peel s (add s x n) (H s (add s x n))=peel s x (H s x) := by
    funext i
    rw [raised]
    simp only [peel,add,Nat.add_mul];omega
  unfold V;rw [p]

end Heights.Dial
