import Board

/-! A bounded obstruction theorem for SetNim. The largest size of a
minimal nonface bounds every stack needed to witness failure. -/
namespace SetNim

variable {n r : Nat} {g : Game n} {x y z f d : V n}

def Circuit (g : Game n) (f : V n) : Prop :=
  ¬ g.face f ∧ ∀ t, t ≤ f → ¬ g.face t → t=f

theorem Circuit.live (h : Circuit g f) : f ≠ 0 := by
  intro e
  exact h.1 (e.symm ▸ g.empty)

theorem Circuit.bit (h : Circuit g f) : Binary f := by
  let t : V n := fun i => min (f i) 1
  have eq : t=f := by
    apply h.2 t (fun _ => Nat.min_le_left _ _)
    exact fun m => h.1 (g.down m (fun i hi => by unfold t; omega))
  intro i
  rw [← eq]
  exact Nat.min_le_right _ _

theorem find_circuit (h : ¬ g.face x) : ∃ f, Circuit g f ∧ f ≤ x := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases t : ∃ z, z ≤ x ∧ ¬ g.face z ∧ z ≠ x
    · obtain ⟨z,l,nz,ne⟩ := t
      obtain ⟨f,hf,u⟩ := ih _ (eq ▸ smaller l ne) nz rfl
      exact ⟨f,hf,trans u l⟩
    · exact ⟨x,⟨h,fun z l nz => Classical.byContradiction fun ne =>
        t ⟨z,l,nz,ne⟩⟩,le_refl x⟩

theorem face_forbids (h : g.face x) (u : Circuit g f) (t : f ≤ x) : False := by
  apply u.1
  apply g.down h
  intro i a
  have := t i
  omega

theorem Circuit.loses (h : Circuit g f) : P g f := by
  rw [P]
  rintro y ⟨d,ne,legal,e⟩ lose
  have lt : mass y < mass f := Move.lt ⟨d,ne,legal,e⟩
  by_cases k : y=0
  · rw [k,zero_add] at e
    exact h.1 (e ▸ legal)
  · have m : g.face y := by
      apply Classical.byContradiction
      intro bad
      have u := h.2 y (e.symm ▸ part y d) bad
      rw [u] at lt
      omega
    exact apart lose (origin g) ⟨y,k,m,(zero_add y).symm⟩

/-- Finite sums, with repetitions and the empty sum allowed. -/
inductive SumOf (A : V n → Prop) : V n → Prop where
  | nil : SumOf A 0
  | cons {z x : V n} : A z → SumOf A x → SumOf A (z+x)

theorem SumOf.join {A : V n → Prop} (h : SumOf A x) (k : SumOf A y) :
    SumOf A (x+y) := by
  induction h with
  | nil => rw [zero_add]; exact k
  | cons hz _ ih => rw [assoc]; exact .cons hz ih

theorem SumOf.single {A : V n → Prop} (h : A f) : SumOf A f := by
  simpa using SumOf.cons h SumOf.nil

abbrev Made (g : Game n) := SumOf (Circuit g)

/-- Take only the summands required to cover f. Picking a necessary
summand reduces the remaining demand strictly, so mass(f) picks suffice. -/
theorem select_cover (s : Made g x) (l : f ≤ x) :
    ∃ u v, Made g u ∧ Made g v ∧ x=u+v ∧ f ≤ u ∧ Box (mass f) u := by
  induction s generalizing f with
  | nil =>
    exact ⟨0,0,.nil,.nil,(zero_add _).symm,l,fun _ => Nat.zero_le _⟩
  | @cons z x hz sx ih =>
    by_cases sub : f ≤ x
    · obtain ⟨u,v,a,b,e,t,h⟩ := ih sub
      exact ⟨u,z+v,a,.cons hz b,by rw [e,← assoc,comm z u,assoc],t,h⟩
    · have drop : f-z ≠ f := by
        intro same
        apply sub
        intro i
        have q := congrFun same i
        have k := l i
        simp only [minus,plus] at q k
        omega
      have less := smaller (sub_le f z) drop
      have need : f-z ≤ x := by
        intro i
        have w := l i
        simp only [plus] at w
        simp only [minus]
        omega
      obtain ⟨u,v,a,b,e,t,h⟩ := ih need
      refine ⟨z+u,v,.cons hz a,b,by rw [e,assoc],?_,?_⟩
      · intro i
        have q := t i
        simp only [minus] at q
        simp only [plus]
        omega
      · intro i
        have q := hz.bit i
        have w := h i
        simp only [plus]
        omega

theorem peel (g : Game n) (x : V n) : ∃ y d, Made g y ∧ g.face d ∧ x=y+d := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases legal : g.face x
    · exact ⟨0,x,.nil,legal,(zero_add x).symm⟩
    obtain ⟨z,h,t⟩ := find_circuit legal
    have e := rest t
    have lt : mass (x-z) < m := by
      have q := mass_add z (x-z)
      rw [e] at q
      have := pos h.live
      omega
    obtain ⟨y,d,a,b,u⟩ := ih _ lt _ rfl
    rw [u,← assoc] at e
    exact ⟨z+y,d,.cons h a,b,e.symm⟩

def RankLE (g : Game n) (r : Nat) := ∀ {f}, Circuit g f → mass f ≤ r

/-- Both ends of the move lie in the box since a move only lowers piles. -/
def SafeBox (g : Game n) (r : Nat) := ∀ {x y}, Box r x → Made g x → Made g y → ¬ Move g x y

def Generated (g : Game n) := ∀ x, P g x ↔ SumOf (Invariant g) x
def Additive (g : Game n) := ∀ {x y}, P g x → P g y → P g (x+y)
def Cancellation (g : Game n) := ∀ {f x}, Circuit g f → Made g x → f ≤ x → Made g (x-f)

theorem cancel (rank : RankLE g r) (safe : SafeBox g r) : Cancellation g := by
  intro f x hf hx le
  obtain ⟨u,v,a,b,e,l,box⟩ := select_cover hx le
  have live : Box r u := fun i => Nat.le_trans (box i) (rank hf)
  obtain ⟨w,d,hw,hd,t⟩ := peel g (u-f)
  have m := rest l
  rw [t,← assoc] at m
  have clean : d=0 := Classical.byContradiction fun ne =>
    safe live a (.cons hf hw) ⟨d,ne,hd,m.symm⟩
  rw [clean,add_zero] at m
  rw [e,← m,assoc,sub_add]
  exact hw.join b

theorem difference (h : Cancellation g) (a : Made g x) (b : Made g y)
    (le : y ≤ x) : Made g (x-y) := by
  induction b generalizing x with
  | nil =>
    have e : x-0=x := by funext i; simp
    rw [e]
    exact a
  | @cons f y hf _ ih =>
    have c := h hf a (trans (part _ _) le)
    have ly : y ≤ x-f := by
      intro i
      have t := le i
      simp only [plus] at t
      simp only [minus]
      omega
    have e : x-(f+y) = x-f-y := by funext i; simp [Nat.sub_sub]
    rw [e]
    exact ih c ly

theorem no_move (h : Cancellation g) (a : Made g x) (b : Made g y) :
    ¬ Move g x y := by
  rintro ⟨d,ne,legal,rfl⟩
  have s := difference h a b (part y d)
  rw [sub_add] at s
  cases s with
  | nil => exact ne rfl
  | cons hf _ => exact face_forbids legal hf (part _ _)

theorem exact_monoid (h : Cancellation g) (x : V n) : P g x ↔ Made g x := by
  apply identify (no_move h)
  intro z bad
  obtain ⟨y,d,a,m,e⟩ := peel g z
  have ne : d ≠ 0 := fun u => bad (by rw [e,u,add_zero]; exact a)
  exact ⟨y,⟨d,ne,m,e⟩,a⟩

theorem is_invariant (h : Cancellation g) (hf : Circuit g f) : Invariant g f := by
  refine ⟨hf.live,hf.bit,fun x => ?_⟩
  rw [exact_monoid h,exact_monoid h,comm x f]
  constructor
  · intro s
    have := h hf s (part _ _)
    rwa [sub_add] at this
  · exact SumOf.cons hf

theorem invariant_sums (h : SumOf (Invariant g) x) : P g x := by
  induction h with
  | nil => exact origin g
  | @cons f z hf _ ih => rw [comm f z]; exact (hf.2.2 z).mpr ih

theorem complete (h : Cancellation g) : Generated g := by
  intro x
  refine ⟨fun p => ?_, invariant_sums⟩
  have s := (exact_monoid h x).mp p
  clear p
  induction s with
  | nil => exact .nil
  | cons hf _ ih => exact .cons (is_invariant h hf) ih

theorem additive (h : Generated g) : Additive g := fun {x y} p q =>
  invariant_sums (((h x).mp p).join ((h y).mp q))

theorem sum_loses (h : Additive g) (s : Made g x) : P g x := by
  induction s with
  | nil => exact origin g
  | cons hf _ ih => exact h hf.loses ih

/-- Even without global generation, the two descriptions agree on
any box in which circuit sums cannot move to each other. -/
theorem box_equivalence (safe : SafeBox g r) (box : Box r x) :
    P g x ↔ Made g x := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind m ih =>
    have prev {z} (mv : Move g x z) : P g z ↔ Made g z := by
      have bz : Box r z := by
        obtain ⟨d,_,_,e⟩ := mv
        rw [e] at box
        exact fun i => Nat.le_trans (part z d i) (box i)
      exact ih _ (eq ▸ mv.lt) bz rfl
    constructor
    · intro p
      obtain ⟨w,d,s,h,e⟩ := peel g x
      by_cases t : d=0
      · rw [e,t,add_zero]; exact s
      · have mv : Move g x w := ⟨d,t,h,e⟩
        exact False.elim (apart p ((prev mv).mpr s) mv)
    · intro h
      rw [P]
      intro y mv v
      exact safe box h ((prev mv).mp v) mv

theorem bounded_moves (rank : RankLE g r) : Generated g ↔ SafeBox g r :=
  ⟨fun h {_ _} _ a b => apart (sum_loses (additive h) a) (sum_loses (additive h) b),
   fun s => complete (cancel rank s)⟩

theorem bounded_play (rank : RankLE g r) :
    Generated g ↔ ∀ x, Box r x → Made g x → P g x := by
  constructor
  · exact fun h _ _ s => sum_loses (additive h) s
  · intro h
    apply (bounded_moves rank).mpr
    intro x y bx a b m
    have by' : Box r y := by
      obtain ⟨d,_,_,e⟩ := m
      rw [e] at bx
      exact fun i => Nat.le_trans (part y d i) (bx i)
    exact apart (h x bx a) (h y by' b) m

theorem closure (rank : RankLE g r) : Generated g ↔ Additive g :=
  ⟨additive,fun h => (bounded_play rank).mpr fun _ _ s => sum_loses h s⟩

theorem all_invariants (h : Generated g) (rank : RankLE g r) :
    Invariant g x ↔ x ≠ 0 ∧ Binary x ∧ Made g x := by
  have c : Cancellation g := cancel rank ((bounded_moves rank).mp h)
  constructor
  · intro t
    exact ⟨t.1,t.2.1,(exact_monoid c _).mp (invariant_sums (.single t))⟩
  · rintro ⟨ne,bit,a⟩
    refine ⟨ne,bit,fun y => ?_⟩
    rw [exact_monoid c,exact_monoid c,comm y x]
    constructor
    · intro s
      have := difference c s a (part x y)
      rwa [sub_add] at this
    · exact a.join

end SetNim
