import Necessary
import Suff
namespace Seven.Clock
set_option maxHeartbeats 1600000

def almost (x : Board) : Prop :=
  D x%2=0 ∧ weight x+x.f+1=2*D x

def stagger (x : Board) : Prop :=
  x.a=1 ∧ x.c=x.b+1 ∧ x.e=x.d+1 ∧ x.b+x.d+2≤x.f ∧ (x.b+x.d+x.f)%2=0

def triple (x : Board) : Prop := x.a=1 ∧ x.c=1 ∧ x.d=x.f

def nugget (x : Board) : Prop := x=⟨1,1,2,2,3,3⟩

def oddShape (x : Board) := stagger x ∨ triple x ∨ nugget x

theorem nozero {x : Board} (s : ordered x) (m : almost x) : x.a>0 := by
  have p := (d_loss _).mpr m.1
  by_cases z : x.a=0
  · let row : Row := ⟨x.b,x.c-x.b,x.d-x.c,x.e-x.d,x.f-x.e⟩
    have e : x = Five.face row := by
      cases x
      simp only [ordered,Five.face,row,Board.mk.injEq] at s z ⊢
      repeat' first | apply And.intro | rfl | trivial | omega
    have t := (Five.correct row).mp (e ▸ p)
    simp only [Five.label,row,Bool.and_eq_true,beq_iff_eq,almost,weight,ordered] at t m s
    omega
  omega

def back (y z : Board) : Prop :=
  moore y z ∧
  ((shape z ∧ weight y+y.f=weight z+z.f+2) ∨
   (oddShape z ∧ weight y+y.f=weight z+z.f+3))

def restoration (x : Board) : Prop :=
  ∀ y, moore x y → weight x=weight y+1 → x.f=y.f → ∃ z, back y z

theorem almost_restore {x : Board} (h : almost x)
    (smaller : ∀ z, weight z<weight x → ordered z → almost z → oddShape z) :
    restoration x := by
  intro y m w same
  have ylo := lower y m.1.2.1
  have a := (dm x).delay h.1 _ ⟨y,m,rfl⟩
  obtain ⟨_,⟨z,l,rfl⟩,v⟩ := (dm y).next (by omega)
  have zlo := lower z l.1.2.1
  have lo := lessMoore _ _ l
  have f := l.1.2.2.2.2.2.2.2
  have lr := l.2
  unfold almost at h
  unfold unit at f
  refine ⟨z,l,?_⟩
  by_cases e : weight z+z.f=2*D z
  · exact .inl ⟨necessary_shape z l.1.2.1 ⟨by omega,e⟩,by omega⟩
  exact .inr ⟨smaller z (by omega) l.1.2.1 ⟨by omega,by omega⟩,by omega⟩

theorem large_back {y z : Board} (b : back y z) (size : 2≤y.a) :
    y.a=2 ∧ y.c=y.b+1 ∧ y.e=y.d+1 := by
  obtain ⟨m,p⟩ := b
  simp only [moore,ordered,drops,unit,weight,shape,paired,special,oddShape,stagger,triple,nugget] at m p
  rcases p with ⟨(h|h),q⟩|⟨(h|h|h),q⟩
  · omega
  · omega
  · omega
  · omega
  · subst z; simp only at m q; omega

end Seven.Clock
