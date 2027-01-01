import Whole
namespace Heights.Example
set_option maxHeartbeats 2300000

def one : Scale Bool := ⟨fun _ => 1,fun _ => by decide,false⟩
def both : Cover Bool := ⟨[false,true],by intro i;cases i <;> simp⟩
def pair (a b : Nat) : Board Bool := fun i => if i then b else a

theorem height (x : Board Bool) : H one x=min (x false) (x true) := by
  apply height_eq
  constructor
  · intro i;cases i <;> simp [one] <;> omega
  · rcases Nat.le_total (x false) (x true) with l|l
    · exact ⟨false,by simp [one];omega⟩
    · exact ⟨true,by simp [one];omega⟩

def rules {k : Nat} (p : 2≤k) : Rules one k where
  allowed u := (∃ j,0<j ∧ j<k ∧ u=pair j j) ∨ u=pair k (k-1)
  bounded := by
    rintro u (⟨j,q,t,rfl⟩|rfl) i <;> cases i <;> simp [one,pair] <;> omega
  nonzero := by
    rintro u (⟨j,q,t,rfl⟩|rfl) <;> exact ⟨false,by simp [pair];omega⟩

variable {k : Nat} (p : 2≤k)

theorem empty (x : Board Bool) (e : x false=0 ∨ x true=0) :
    Loss one (rules p) both x := by
  rw [Loss]
  rintro y ⟨u,w,g⟩
  have a := g false
  have b := g true
  change (∃ j,0<j ∧ j<k ∧ u=pair j j) ∨ u=pair k (k-1) at w
  rcases w with ⟨j,q,t,rfl⟩|rfl <;> simp [pair] at a b <;> omega

theorem small (x : Board Bool) (a : 0<H one x) (b : H one x<k) :
    ¬Loss one (rules p) both x := by
  intro h
  let j := H one x
  let y : Board Bool := fun i => x i-j
  have l := height x
  have m : Move one (rules p) x y := by
    refine ⟨pair j j,Or.inl ⟨j,a,b,rfl⟩,?_⟩
    intro i;cases i <;> simp only [y,j,pair,if_true,Bool.false_eq_true,if_false] <;> omega
  exact (recursive one (rules p) both x).mp h y m
    (empty p y (by simp only [y,j];omega))

theorem special (x : Board Bool) (r : x false=k) (b : k≤x true+1) :
    ¬Loss one (rules p) both x := by
  let y := pair 0 (x true-(k-1))
  have m : Move one (rules p) x y := by
    refine ⟨pair k (k-1),Or.inr rfl,?_⟩
    intro i;cases i <;> simp [pair,y] <;> omega
  intro h
  exact (recursive one (rules p) both x).mp h y m (empty p y (.inl rfl))

theorem passes : Check one (Loss one (rules p) both) (k+1) k := by
  intro x g
  have a := height x
  have b := g false
  have c := g true
  simp only [one,Nat.mul_one] at b c
  by_cases l : H one x=0
  · exact iff_of_true (empty p x (by omega)) (by rw [l];exact Nat.dvd_zero _)
  have v : ¬k+1 ∣ H one x := by
    intro t
    have := Nat.le_of_dvd (show 0<H one x by omega) t
    omega
  by_cases f : H one x<k
  · exact iff_of_false (small p x (by omega) f) v
  exact iff_of_false (special p x (by omega) (by omega)) v

theorem fails : Loss one (rules p) both (pair (k+1) k) := by
  rw [Loss]
  rintro y ⟨u,w,g⟩
  have a := g false
  have b := g true
  have e := height y
  change (∃ j,0<j ∧ j<k ∧ u=pair j j) ∨ u=pair k (k-1) at w
  rcases w with ⟨j,q,t,rfl⟩|rfl <;> simp [pair] at a b <;>
    exact small p y (by omega) (by omega)

theorem sharp :
    Check one (Loss one (rules p) both) (k+1) k ∧
    ¬Check one (Loss one (rules p) both) (k+1) (k+1) := by
  refine ⟨passes p,?_⟩
  intro g
  have b : Box one (k+1) (pair (k+1) k) := by intro i;cases i <;> simp [one,pair]
  have w := (g _ b).mp (fails p)
  rw [height] at w
  simp [pair] at w
  have := Nat.le_of_dvd (show 0<k by omega) w
  omega

theorem puzzle : Loss one (rules (k:=10) (by decide)) both (pair 11 10) ∧
    ¬Loss one (rules (k:=10) (by decide)) both (pair 10 11) :=
  ⟨fails _,special _ _ rfl (by decide)⟩

end Heights.Example
