import Spike
namespace Nested
set_option maxHeartbeats 2100000

def Trials (x : Board) :=
  lo x=hi x ∧ ∀ (a : Board) (n d : Nat) (b : Board), x=a++(n,d)::b →
    lo (spike a n d b)=hi (spike a n d b)

theorem last_part (x : Board) (h : x≠[]) :
    ∃ a n d, x=a++[(n,d)] := by
  induction x with
  | nil => contradiction
  | cons i x ih =>
    by_cases e : x=[]
    · subst x;exact ⟨[],i.1,i.2,rfl⟩
    obtain ⟨a,n,d,g⟩ := ih e
    exact ⟨i::a,n,d,by rw [g];rfl⟩

theorem face {x : Board} (q : Trials x) (a b : Board) (e : x=a++b) (h : a≠[]) :
    mass a+lo b=lo x*(cap a+1) ∧ lo b=hi b := by
  obtain ⟨p,n,d,rfl⟩ := last_part a h
  have m : x=p++(n,d)::b := by simpa using e
  exact exposed p b n d (lo x) (by rw [← m];exact ⟨rfl,q.1.symm⟩) (q.2 p n d b m)

theorem full {x : Board} (q : Trials x) (h : x≠[]) :
    mass x=lo x*(cap x+1) := by
  have u := (face q x [] (by simp) h).1
  have e : lo []=0 := by simp [lo,level]
  rw [e,Nat.add_zero] at u;exact u

theorem slice {x : Board} (q : Trials x) (a b : Board) (e : x=a++b) (h : a≠[])
    (n : b≠[]) : mass a=lo x*cap a := by
  obtain ⟨w,s⟩ := face q a b e h
  have t := full q (by rw [e];exact List.append_ne_nil_of_left_ne_nil h _)
  have j : lo x≤lo b := by
    have k := upper b [] n
    have t' : mass a+mass b=lo x*(cap a+cap b+1) := by
      simpa only [e,mass_add,cap_add] using t
    rw [List.append_nil,← s] at k
    apply Classical.byContradiction;intro m
    have l := Nat.mul_lt_mul_of_pos_right (show lo b<lo x by omega) (cap_pos n)
    simp only [Nat.mul_add,Nat.mul_one] at t' w k
    omega
  have u : lo b≤lo x := by
    obtain ⟨c,d,v,y,z⟩ := hit_lo n
    have f := (face q (a++c) d (by rw [e,v,List.append_assoc])
      (List.append_ne_nil_of_left_ne_nil h _)).1
    apply Classical.byContradiction;intro g
    have r := Nat.mul_lt_mul_of_pos_right (show lo x<lo b by omega) (cap_pos y)
    simp only [mass_add,cap_add,Nat.mul_add,Nat.mul_one] at f z w
    omega
  rw [Nat.mul_add,Nat.mul_one] at w
  omega

def clear (x : Board) : Board := x.map (fun z => (0,z.2))

theorem empty_mass (x : Board) : mass (clear x)=0 ∧ cap (clear x)=cap x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i x ih =>
    simp only [clear,List.map_cons,mass,cap] at *;omega

def Shape (r : Nat) (x : Board) :=
  ∀ a b : Board,x=a++b → a≠[] →
    mass a=r*cap a+(if b=[] then r else 0)

theorem shape {x : Board} (q : Trials x) : Shape (lo x) x := by
  intro a b e h
  by_cases f : b=[]
  · subst b;rw [List.append_nil] at e
    subst a
    rw [full q h,Nat.mul_add,Nat.mul_one];simp
  · rw [if_neg f,Nat.add_zero]
    exact slice q a b e h f

theorem rigid {r : Nat} {x : Board} (s : Shape r x) : shift r (clear x)=x := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    obtain ⟨n,d⟩ := i
    have m := s [(n,d)] x rfl (by simp)
    simp only [mass,cap,Nat.add_zero] at m
    have e : (if clear x=[] then r else 0)=(if x=[] then r else 0) := by simp [clear]
    have z : Shape r x := by
      intro a b l u
      have t := s ((n,d)::a) b (by rw [l];rfl) (by simp)
      have f : x≠[] := by rw [l];exact List.append_ne_nil_of_left_ne_nil u b
      rw [if_neg f] at m
      simp only [mass,cap,Nat.mul_add] at t
      simp only [Nat.mul_add] at m
      omega
    change shift r ((0,d)::clear x)=(n,d)::x
    rw [shift,e,ih z,Nat.zero_add,← m]

end Nested
