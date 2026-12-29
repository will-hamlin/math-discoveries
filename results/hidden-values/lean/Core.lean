import Locks

/-! The maximal protected subset stays fixed when a move reveals one group or fewer. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

/-- A subset that survives every deletion exposing at most r hidden dots. -/
def Closed (E : Graph V) (r : Nat) (s : SetOf V) :=
  ∀ x y, s y → E y x → r<size (linked E s x)

def core (E : Graph V) (p : SetOf V) (r : Nat) :=
  fun y => ∃ s, sub s (E.Hidden p) ∧ Closed E r s ∧ s y

def loose (E : Graph V) (p : SetOf V) (r : Nat) :=
  fun y => E.Hidden p y ∧ ¬core E p r y

def count (E : Graph V) (p : SetOf V) (r : Nat) := size (loose E p r)
def steps (E : Graph V) (p : SetOf V) (r : Nat) := count E p r / r

theorem core_in : sub (core E p r) (E.Hidden p) :=
  fun y ⟨_,u,_,a⟩ => u y a

theorem fixed (E : Graph V) (p : SetOf V) (r : Nat) : Closed E r (core E p r) := by
  rintro x y ⟨s,u,c,b⟩ t
  exact Nat.lt_of_lt_of_le (c x y b t)
    (monotone (fun i z => ⟨⟨s,u,c,z.1⟩,z.2⟩))

theorem core_same (m : E.Move p q) (u : size (gains E p q)≤r) :
    core E p r=core E q r := by
  have h : sub (core E p r) (E.Hidden q) := by
    intro y v
    apply byContradiction; intro absent
    have hit : gains E p q y := ⟨core_in _ v,absent⟩
    obtain ⟨x,l,t⟩ := witness m hit
    have lo := fixed E p r x y v t
    have hi : size (linked E (core E p r) x)≤size (gains E p q) :=
      monotone (fun i z => covers m l i ⟨core_in _ z.1,z.2⟩)
    omega
  funext y
  apply propext
  exact ⟨fun v => ⟨_,h,fixed _ _ _,v⟩,
    fun ⟨s,k,c,w⟩ => ⟨s,fun z a => old m.1 (k z a),c,w⟩⟩

theorem count_step (m : E.Move p q) (u : size (gains E p q)≤r) :
    count E p r=count E q r+size (gains E p q) := by
  have e := core_same m u
  apply add (fun _ d a => a.2 d.1)
  intro y
  unfold loose gains
  rw [e]
  constructor
  · intro v
    by_cases h : E.Hidden q y
    · exact .inl ⟨h,v.2⟩
    · exact .inr ⟨v.1,h⟩
  · rintro (⟨v,w⟩|⟨v,w⟩)
    · exact ⟨old m.1 v,w⟩
    · exact ⟨v,fun h => w (core_in _ h)⟩

theorem fewer (a : Grouped E p r) (m : E.Move p q) (u : size (gains E p q)=r) :
    steps E p r=steps E q r+1 := by
  have v := count_step m (Nat.le_of_eq u)
  unfold steps
  rw [v,u,Nat.add_div_right _ a.positive]

def Key (E : Graph V) (p : SetOf V) (r : Nat) (x : V) :=
  E.Ready p x ∧ size (opens E p x)=r

theorem next_key (a : Grouped E p r) (u : 0<count E p r) : ∃ x, Key E p r x := by
  apply byContradiction; intro b
  have stable : Closed E r (E.Hidden p) := by
    intro x y v t
    have w := wide a (x:=x) (y:=y) ⟨v,t⟩
    apply Nat.lt_of_le_of_ne w
    intro z
    have ready : E.Ready p x := by
      have f : ¬p x := fun h => v.2 ⟨x,h,t⟩
      exact (ready_or_hidden f).resolve_right (fun h => a.separate _ v _ h t)
    exact b ⟨x,ready,z.symm⟩
  obtain ⟨y,v,w⟩ := pos.mp u
  exact w ⟨_,fun _ l => l,stable,v⟩

end
end StoneValues.HiddenGame
