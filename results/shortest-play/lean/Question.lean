import Length
namespace Seven.Clock

/-- An outcome and two adjacent lengths using just the sizes of the piles. -/
def tightRow (x : Board) : Prop :=
  (x.a=0 ∧ x.b=x.c ∧ x.d=x.e ∧ x.b+x.d≤x.f ∧ (x.b+x.d+x.f)%2=0) ∨
  (x.a=1 ∧ x.d=1 ∧ x.e=2 ∧ x.f%2=1)

def nextRow (x : Board) : Prop :=
  (x.a=1 ∧ x.c=x.b+1 ∧ x.e=x.d+1 ∧ x.b+x.d+2≤x.f ∧ (x.b+x.d+x.f)%2=0) ∨
  (x.a=1 ∧ x.c=1 ∧ x.d=x.f) ∨ x=⟨1,1,2,2,3,3⟩

def T (x : Board) := weight x + x.f
def L (x : Board) := T x / 2

/-- At most 21 ordinary one- or two-pile moves to inspect. -/
def fast (x : Board) : Prop :=
  tightRow x ∨ (L x%2=1 ∧ ∃ y, moore x y ∧
    ((tightRow y ∧ T y+2=2*L x) ∨ (nextRow y ∧ T y+3=2*L x)))

def Classification : Prop :=
  ∀ x, ordered x →
    (loss x ∧ 2*D x=T x ↔ tightRow x) ∧
    (loss x ∧ 2*D x=T x+1 ↔ nextRow x) ∧
    (D x=L x ↔ fast x)

def Timing : Prop :=
  ∀ y t, ordered y → y.f≤t → Shift y t →
    (weight y+t)%4=0 ∧
    ∀ x g, ordered x → x.f≤g →
      R (plus x y) (g+t)+D x=R x g+D (plus x y) ∧
      (¬ fast x → R (plus x y) (g+t)=R x g+(weight y+t)/2)

end Seven.Clock
