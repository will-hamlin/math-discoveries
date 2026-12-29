import Core

/-! All moves that reveal one group and leave exactly r free dots. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

/-- Play every ready dot whose hidden neighbors lie in the prescribed set. -/
def eligible (E : Graph V) (p s : SetOf V) :=
  fun x => E.Ready p x ∧ sub (opens E p x) s

def sweep (E : Graph V) (p : SetOf V) (x : V) :=
  take p (eligible E p (opens E p x))

def Small (E : Graph V) (p q : SetOf V) (r : Nat) :=
  E.Move p q ∧ size (gains E p q)=r ∧ size (E.Free q)=r

omit [Covered V] in
theorem start (t : E.Ready p x) : E.Move p (sweep E p x) :=
  can (fun _ d => d.1) ⟨x,t,fun _ v => v⟩

omit [Covered V] in
theorem hit (t : E.Ready p x) : gains E p (sweep E p x)=opens E p x := by
  funext y
  apply propext
  constructor
  · intro u
    obtain ⟨z,⟨v,w⟩,e⟩ := witness (start t) u
    exact (v.resolve_left w).2 y ⟨u.1,e⟩
  · exact covers (start t) (x:=x) ⟨Or.inr ⟨t,fun _ v => v⟩,t.1⟩ y

omit [Covered V] in
theorem clear_all (a : Independent E p) (t : E.Ready p x) :
    E.Free (sweep E p x)=opens E p x := by
  have m := start t
  rw [←hit t]
  funext y; apply propext
  refine ⟨fun u => ?_,newly a m _⟩
  have b : ¬E.Ready p y := by
    intro v
    apply u.1.1
    refine .inr ⟨v,fun z l => ?_⟩
    rw [←hit t]
    exact ⟨l.1,u.2 _ l.2⟩
  exact ⟨appears m u.1 b,disjoint u.1⟩

theorem sweep_small (a : Grouped E p r) (v : Key E p r x) :
    Small E p (sweep E p x) r :=
  ⟨start v.1,by rw [hit v.1,v.2],by rw [clear_all a.separate v.1,v.2]⟩

theorem same_size {P Q : SetOf V} (u : sub P Q) (b : size Q≤size P) : P=Q := by
  funext y
  apply propext
  exact ⟨u _,fun q => byContradiction (fun no => Nat.not_lt.mpr b (strict u no q))⟩

theorem forced_sweep (a : Grouped E p r) (s : Small E p q r) :
    ∃ x, Key E p r x ∧ q=sweep E p x := by
  have w : 0<size (gains E p q) := by rw [s.2.1]; exact a.positive
  obtain ⟨y,v⟩ := pos.mp w
  obtain ⟨x,b,e⟩ := witness s.1 v
  have t := s.1.2.2 x b.1 b.2
  have z := wide a (x:=x) (y:=y) ⟨v.1,e⟩
  have eq : opens E p x=gains E p q := same_size (covers s.1 b) (by rw [s.2.1]; assumption)
  have f : gains E p q=E.Free q := same_size (newly a.separate s.1) (by rw [s.2.1,s.2.2]; exact Nat.le_refl _)
  refine ⟨x,⟨t,by rw [eq,s.2.1]⟩,?_⟩
  funext i; apply propext
  constructor
  · intro u
    by_cases d : p i
    · exact .inl d
    · exact .inr ⟨s.1.2.2 i u d,eq.symm ▸ covers s.1 (x:=i) ⟨u,d⟩⟩
  · rintro (d|⟨h,k⟩)
    · exact s.1.1 _ d
    · apply byContradiction; intro absent
      have ready := stay s.1.1 h absent
      have free : E.Free q i := by
        refine ⟨ready,fun j l b' => ?_⟩
        have hidden := old s.1.1 b'
        have touch : opens E p x j := k j ⟨hidden,l⟩
        rw [eq] at touch
        exact touch.2 b'
      rw [←f] at free
      exact disjoint h free.1

theorem possible (a : Grouped E p r) : 0<count E p r ↔ ∃ q, Small E p q r := by
  constructor
  · intro h
    obtain ⟨x,u⟩ := next_key a h
    exact ⟨_,sweep_small a u⟩
  · rintro ⟨q,t⟩
    have h := count_step t.1 (Nat.le_of_eq t.2.1)
    have v := a.positive
    rw [t.2.1] at h
    omega

theorem exact_count (a : Grouped E p r) : steps E p r*r=count E p r := by
  induction e : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases z : count E p r=0
    · simp [steps,z]
    obtain ⟨q,t⟩ := (possible a).mp (Nat.pos_of_ne_zero z)
    have b := count_step t.1 (Nat.le_of_eq t.2.1)
    rw [fewer a t.1 t.2.1,Nat.succ_mul,ih _ (e ▸ lowers t.1) (persist a t.1) rfl]
    rw [b,t.2.1]

end
end StoneValues.HiddenGame
