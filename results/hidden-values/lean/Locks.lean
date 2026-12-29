import Quiet

/-! Each hidden dot has at least r copies including itself. Newly available dots are free. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

def Independent (E : Graph V) (p : SetOf V) :=
  ∀ x, E.Hidden p x → ∀ y, E.Hidden p y → ¬E x y

def twins (E : Graph V) (p : SetOf V) (y : V) :=
  fun z => E.Hidden p z ∧ ∀ x, E y x ↔ E z x

structure Grouped (E : Graph V) (p : SetOf V) (r : Nat) : Prop where
  positive : 0<r
  separate : Independent E p
  together : ∀ y, E.Hidden p y → r≤size (twins E p y)

def linked (E : Graph V) (s : SetOf V) (x : V) := fun y => s y ∧ E y x
def opens (E : Graph V) (p : SetOf V) (x : V) := linked E (E.Hidden p) x
def gains (E : Graph V) (p q : SetOf V) := fun y => E.Hidden p y ∧ ¬E.Hidden q y

theorem singles (a : Independent E p) : Grouped E p 1 := by
  refine ⟨by decide,a,fun y t => ?_⟩
  exact pos.mpr ⟨y,t,fun _ => Iff.rfl⟩

omit [Covered V] in
theorem appears (m : E.Move p q) (h : E.Ready q y) (b : ¬E.Ready p y) :
    E.Hidden p y := (ready_or_hidden (fun t => h.1 (m.1 _ t))).resolve_left b

omit [Covered V] in
theorem newly (a : Independent E p) (m : E.Move p q) :
    sub (gains E p q) (E.Free q) := by
  rintro y ⟨oldh,c⟩
  exact ⟨(ready_or_hidden (untouched m oldh)).resolve_right c,
    fun z t b => a z (old m.1 b) y oldh t⟩

omit [Covered V] in
theorem witness (m : E.Move p q) (t : gains E p q y) :
    ∃ x, fresh p q x ∧ E y x := by
  obtain ⟨x,l,b⟩ := ((ready_or_hidden (untouched m t.1)).resolve_right t.2).2
  exact ⟨x,⟨l,fun d => t.1.2 ⟨x,d,b⟩⟩,b⟩

omit [Covered V] in
theorem covers (_m : E.Move p q) (w : fresh p q x) :
    sub (opens E p x) (gains E p q) :=
  fun _ t => ⟨t.1,fun v => v.2 ⟨x,w.1,t.2⟩⟩

theorem persist (a : Grouped E p r) (m : E.Move p q) : Grouped E q r := by
  refine ⟨a.positive,fun x t y u => a.separate x (old m.1 t) y (old m.1 u),?_⟩
  intro y t
  apply Nat.le_trans (a.together y (old m.1 t))
  apply monotone
  rintro z ⟨v,g⟩
  refine ⟨⟨untouched m v,?_⟩,g⟩
  rintro ⟨x,f,l⟩
  exact t.2 ⟨x,f,(g x).mpr l⟩

theorem wide (a : Grouped E p r) (v : opens E p x y) : r≤size (opens E p x) := by
  apply Nat.le_trans (a.together y v.1)
  exact monotone (fun _ t => ⟨t.1,(t.2 _).mp v.2⟩)

theorem many (a : Grouped E p r) (m : E.Move p q) (t : gains E p q y) :
    r≤size (gains E p q) := by
  obtain ⟨x,h,e⟩ := witness m t
  exact Nat.le_trans (wide a (x:=x) (y:=y) ⟨t.1,e⟩) (monotone (covers m h))

omit [Covered V] in
theorem active (m : E.Move p q) :
    (¬sub (fresh p q) (E.Free p)) ↔ ∃ y, gains E p q y := by
  constructor
  · intro u
    apply byContradiction; intro b; apply u
    rintro x ⟨v,t⟩
    exact ⟨m.2.2 _ v t,fun y e h => b ⟨y,covers m (x:=x) ⟨v,t⟩ y ⟨h,e⟩⟩⟩
  · rintro ⟨y,h⟩ k
    obtain ⟨x,u,v⟩ := witness m h
    exact (k x u).2 y v h.1

end
end StoneValues.HiddenGame
