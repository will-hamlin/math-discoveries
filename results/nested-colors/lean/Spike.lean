import Shift
namespace Nested
set_option maxHeartbeats 2800000

/-- Two or more units of slack cannot contribute one full level each. -/
theorem Cut.strict {x y : Board} {s : Nat} (g : Cut s x y) (h : 2≤s) :
    lo x<hi y+s := by
  by_cases e : x=[]
  · subst x;simp only [lo,level];omega
  obtain ⟨a,b,rfl,w,k⟩ := hit_lo e
  obtain ⟨u,v,rfl,l,t⟩ := g.split
  have q := l.info
  have f := upper u v (size_ne w q.2.1)
  have r := t.bounded
  rw [← q.1] at f
  apply Classical.byContradiction;intro p
  have z := Nat.mul_le_mul_right (cap a+1) (show hi (u++v)+s≤lo (a++b) by omega)
  rw [Nat.add_mul,Nat.mul_add s,Nat.mul_one] at z
  have j := Nat.mul_le_mul_right (cap a) h
  have := cap_pos w
  omega

def spike (a : Board) (n d : Nat) (b : Board) :=
  a++(n+(cap a+d+1+1),d)::b

theorem spike_cut (s : Nat) (a : Board) (n d : Nat) (b : Board) :
    Cut s (a++(n+(cap a+d+1+s),d)::b) (a++(n,d)::b) := by
  apply (idle s a).join
  exact .cons (by omega) (by omega) (idle _ _)

theorem unmerged {p a b : Board} {n d r : Nat}
    (w : p≠[]) (h : hi ((p++a)++(n,d)::b)=r)
    (j : (r+1)*(cap p+1)≤mass p+lo (a++(n+(cap (p++a)+d+1+1),d)::b)) :
    False := by
  have t := (spike_cut (cap p+1) a n d b).strict (by have := cap_pos w;omega)
  have q := upper p (a++(n,d)::b) w
  rw [← List.append_assoc,h] at q
  rw [cap_add,show cap p+cap a+d+1+1=cap a+d+1+(cap p+1) by omega,Nat.add_mul] at j
  omega

/-- If adding a single-color block preserves a losing position, the
maximum must be attained by ending its first segment at that color. -/
theorem exposed (a b : Board) (n d r : Nat)
    (hx : lo (a++(n,d)::b)=r ∧ hi (a++(n,d)::b)=r)
    (hy : lo (spike a n d b)=hi (spike a n d b)) :
    mass (a++[(n,d)])+lo b=r*(cap (a++[(n,d)])+1) ∧ lo b=hi b := by
  have t := spike_cut 1 a n d b
  have f : r+1≤lo (spike a n d b) := by
    have z := t.falls.2 (by rw [mass_add,mass_add,mass,mass];omega)
    rw [hx.1] at z
    unfold spike at *;omega
  have ne : spike a n d b≠[] := by simp [spike]
  obtain ⟨p,v,q,w,g⟩ := hit_lo ne
  have j := Nat.le_trans (Nat.mul_le_mul_right (cap p+1) f) g
  unfold spike at q
  rcases List.append_eq_append_iff.mp q with ⟨u,pu,uv⟩|⟨u,au,vu⟩
  · cases u with
    | nil =>
      rw [List.append_nil] at pu
      subst p
      rw [List.nil_append] at uv
      subst v
      apply False.elim
      exact unmerged (a:=[]) (b:=b) (n:=n) (d:=d) (r:=r) w
        (by simpa using hx.2) (by simpa using j)
    | cons i u =>
      rw [List.cons_append,List.cons.injEq] at uv
      obtain ⟨rfl,rfl⟩ := uv
      subst p
      let a0 := a++(n,d)::u
      have h := upper a0 v (by simp [a0])
      have s : hi (a0++v)=r := by simpa [a0] using hx.2
      rw [s] at h
      have z := adjacent v
      unfold a0 at h
      simp only [mass_add,cap_add,cap,mass,Nat.add_mul] at j h
      have z0 : u=[] := by
        by_cases l : u=[]
        · exact l
        · have := cap_pos l;omega
      subst u
      simp only [cap,mass,mass_add,cap_add,List.nil_append]
      simp only [mass,cap] at h j
      omega
  · subst a
    subst v
    exact False.elim (unmerged w hx.2 j)

end Nested
