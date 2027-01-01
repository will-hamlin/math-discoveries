import Error

namespace Seven.Clock
set_option maxHeartbeats 3000000

/-- The least possible even value consistent with 2D = sum + max. -/
def minimal (x : Board) := D x % 2=0 ∧ weight x+x.f=2*D x

def paired (x : Board) : Prop :=
  x.a=0 ∧ x.b=x.c ∧ x.d=x.e ∧ x.b+x.d≤x.f ∧ (x.b+x.d+x.f)%2=0

def special (x : Board) : Prop :=
  x.a=1 ∧ x.b=1 ∧ x.c=1 ∧ x.d=1 ∧ x.e=2 ∧ x.f%2=1

def shape (x : Board) := paired x ∨ special x

/-- After an arbitrary one-token move on the first five piles a best reply
must take the largest pile and one other pile to another equality case. -/
theorem restore {x y : Board} (p : minimal x) (m : moore x y)
    (one : weight x=weight y+1) (same : x.f=y.f) :
    ∃ z, moore y z ∧ weight y=weight z+2 ∧ y.f=z.f+1 ∧ minimal z := by
  obtain ⟨oddY,sm⟩ := (dm x).delay p.1 _ ⟨y,m,rfl⟩
  have l := lower y m.1.2.1
  obtain ⟨_,⟨z,mz,rfl⟩,b⟩ := (dm y).next (by omega)
  have k := lower z mz.1.2.1
  refine ⟨z,mz,?_⟩
  unfold minimal at p ⊢
  unfold moore drops unit at mz
  omega

/-- All ways to be one small decrement from a paired or exceptional row. -/
def near (x : Board) : Prop :=
  (x.a=1 ∧ x.b=x.c ∧ x.d=x.e) ∨
  (x.a=0 ∧ x.c=x.b+1 ∧ x.d=x.e) ∨
  (x.a=0 ∧ x.c=x.b ∧ x.e=x.d+1) ∨
  (x.a=1 ∧ x.d=1 ∧ x.e=3) ∨
  (x.a=1 ∧ x.c=1 ∧ x.d=2 ∧ x.e=2)

theorem near_of {y z : Board} (m : moore y z) (w : weight y=weight z+2)
    (f : y.f=z.f+1) (t : shape z) : near y ∧ weight y≤3*y.f := by
  simp only [ordered,moore,drops,unit,weight,shape,paired,special,near] at *
  have move : y.a=z.a+1 ∨ y.b=z.b+1 ∨ y.c=z.c+1 ∨ y.d=z.d+1 ∨ y.e=z.e+1 := by omega
  rcases t with t|t
  · refine ⟨?_,by omega⟩
    rcases move with i|i|i|i|i
    · left; omega
    · omega
    · right; left; omega
    · omega
    · right; right; left; omega
  · refine ⟨?_,by omega⟩
    rcases move with i|i|i|i|i
    · omega
    · omega
    · omega
    · right; right; right; right; omega
    · right; right; right; left; omega

def tests (x : Board) : Prop :=
  (0<x.a → near {x with a:=x.a-1}) ∧
  (x.a<x.b → near {x with b:=x.b-1}) ∧
  (x.b<x.c → near {x with c:=x.c-1}) ∧
  (x.c<x.d → near {x with d:=x.d-1}) ∧
  (x.d<x.e → near {x with e:=x.e-1})

def alternatives (x : Board) : Prop :=
  (x.a=0 ∧ x.b=x.c ∧ x.d=x.e) ∨ (x.a=1 ∧ x.d=1 ∧ x.e=2) ∨
  (x.a%2=0 ∧ x.b%2=0 ∧ x.c%2=0 ∧ x.d%2=0 ∧ x.e=2 ∧ x.f%2=1) ∨
  (x.a=0 ∧ x.b=0 ∧ x.c=1 ∧ x.d=1 ∧ x.e=2 ∧ x.f%2=0) ∨
  (x.a=1 ∧ x.b=1 ∧ x.c=2 ∧ x.d=2 ∧ x.e=2 ∧ x.f%2=0) ∨
  (x.a=1 ∧ x.b=1 ∧ x.c=1 ∧ x.d=2 ∧ x.e=3 ∧ x.f%2=0)

end Seven.Clock
