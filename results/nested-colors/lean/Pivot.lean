import Interlace
namespace Nested
set_option maxHeartbeats 2100000

def gain (r : Nat) (a b : Board) := mass a+lo b-r*cap a

/-- The shortest nonempty prefix maximizing the surplus at level r. -/
structure Pivot (r : Nat) (a b : Board) : Prop where
  ne : a≠[]
  best : ∀ c d : Board,c≠[] → a++b=c++d →
    gain r c d≤gain r a b ∧ (c.length<a.length → gain r c d<gain r a b)

theorem select_pivot (r : Nat) (x : Board) (h : x≠[]) :
    ∃ a b : Board,x=a++b ∧ Pivot r a b := by
  cases x with
  | nil => contradiction
  | cons z x =>
    let f (i : Nat) := gain r (z::x.take i) (x.drop i)
    let j := first f x.length
    refine ⟨z::x.take j,x.drop j,by simp,by simp,?_⟩
    intro a b w d
    cases a with
    | nil => contradiction
    | cons i a =>
      simp only [List.cons_append,List.cons.injEq,List.take_append_drop] at d
      obtain ⟨rfl,e⟩ := d
      have g : a.length≤x.length := by rw [e];simp
      have t := (best f x.length).2 a.length g
      have r : f a.length=gain r (z::a) b := by unfold f;rw [e];simp
      rw [r] at t
      refine ⟨t.1,fun k => t.2 ?_⟩
      simp only [List.length_cons,List.length_take] at k
      change a.length<j
      omega

structure Ready (r t : Nat) (a b : Board) : Prop where
  ne : a≠[]
  edge : mass a+lo b=r*(cap a+1)+t
  limit : t≤cap a
  tail : lo b≤r
  partials : ∀ u v : Board,a=u++v → v≠[] →
    mass u≤r*cap u+t ∧ mass u≤r*cap u+cap u

theorem balance {a b : Board} {r : Nat} (p : Pivot r a b)
    (e : lo (a++b)=r) : ∃ t, Ready r t a b := by
  have f : r*(cap a+1)≤mass a+lo b := by
    obtain ⟨c,d,z,w,q⟩ := hit_lo (List.append_ne_nil_of_left_ne_nil p.ne b)
    rw [e,Nat.mul_add,Nat.mul_one] at q
    have j := (p.best c d w z).1
    unfold gain at j
    rw [Nat.mul_add,Nat.mul_one]
    by_cases h : r=0
    · rw [h];simp
    · omega
  let t := mass a+lo b-r*(cap a+1)
  have line : mass a+lo b=r*(cap a+1)+t := by unfold t;omega
  have bound : t≤cap a := by
    have j := lower a b p.ne
    rw [e,Nat.add_mul] at j
    omega
  have eq : gain r a b=r+t := by
    rw [Nat.mul_add,Nat.mul_one] at line
    unfold gain;omega
  have z : lo b≤r := by
    by_cases n : b=[]
    · subst b;simp [lo,level]
    obtain ⟨u,v,k,h,q⟩ := hit_lo n
    have j := (p.best (a++u) v (List.append_ne_nil_of_left_ne_nil p.ne u)
      (by rw [k,List.append_assoc])).1
    rw [eq] at j
    simp only [gain,mass_add,cap_add,Nat.mul_add] at j
    apply Classical.byContradiction;intro l
    have w := Nat.mul_lt_mul_of_pos_right (show r<lo b by omega) (cap_pos h)
    rw [Nat.mul_add,Nat.mul_one] at q line
    omega
  refine ⟨t,p.ne,line,bound,z,?_⟩
  intro u v a0 h
  by_cases w : u=[]
  · subst u;simp [mass,cap]
  have m := (p.best u (v++b) w (by rw [a0,List.append_assoc])).2
    (by rw [a0,List.length_append];have := List.length_pos_iff.mpr h;omega)
  rw [eq] at m
  unfold gain at m
  have n : r≤lo (v++b) := by
    have j := lower v b h
    apply Classical.byContradiction;intro l
    have mul := Nat.mul_le_mul_right (cap v)
      (show lo (v++b)+1≤r by omega)
    rw [a0,mass_add,cap_add,Nat.mul_add,Nat.mul_one,Nat.mul_add] at line
    rw [Nat.mul_add,Nat.mul_one] at j
    omega
  have j := lower u (v++b) w
  rw [← List.append_assoc,← a0,e,Nat.add_mul] at j
  rw [Nat.mul_add r (cap u),Nat.mul_one] at j
  omega

end Nested
