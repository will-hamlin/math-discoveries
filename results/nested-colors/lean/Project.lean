import Fill
namespace Nested
set_option maxHeartbeats 2100000

/-- The ceiling after attaching a block. q accounts for the excess on
the part of the block not yet processed. -/
theorem attach (a b : Board) (r q : Nat) (e : mass a+hi b=r*(cap a+1)+q)
    (f : Fits r q a) (u : hi b≤r) : hi (a++b)≤r+q := by
  induction n : a.length using Nat.strongRecOn generalizing a q with
  | ind i ih =>
    by_cases w : a=[]
    · subst a;simp;omega
    obtain ⟨p,t,k,h,g⟩ := hit_hi (List.append_ne_nil_of_left_ne_nil w b)
    apply Classical.byContradiction;intro z
    have bound := Nat.mul_le_mul_right (cap p+1)
        (show r+q+1≤hi (a++b) by omega)
    rw [Nat.add_mul,Nat.add_mul] at bound
    have p0 := Nat.mul_le_mul_left q (show 1≤cap p+1 by omega)
    have goal : mass p+hi t≤r*(cap p+1)+q := by
      rcases List.append_eq_append_iff.mp k with ⟨v,pv,bv⟩|⟨v,av,tv⟩
      · subst p;subst b
        by_cases y : v=[]
        · subst v;simp at *;omega
        have j := upper v t y
        have l := Nat.mul_le_mul_right (cap v) u
        simp only [mass_add,cap_add,Nat.mul_add,Nat.mul_one] at *
        omega
      · subst a;subst t
        by_cases y : v=[]
        · subst v;simp at e ⊢;omega
        have d := f p v rfl y
        let s := q+r*cap p-mass p
        have j := ih v.length (n ▸ smaller h v) v s
          (by
            simp only [mass_add,cap_add,Nat.mul_add,Nat.mul_one] at e ⊢
            unfold s;omega)
          (by
            intro l m z0 h0
            have k0 := f (p++l) m (by rw [z0,List.append_assoc]) h0
            simp only [mass_add,cap_add,Nat.mul_add] at k0
            unfold s;omega) rfl
        unfold s at j
        rw [Nat.mul_add,Nat.mul_one]
        omega
    omega

/-- A legal weak cut to equality of both rounded levels, preserving the
lower one. It removes at least one counter whenever the levels differ. -/
theorem project (x : Board) :
    ∃ y,Cut 0 x y ∧ lo y=lo x ∧ hi y=lo x := by
  induction e : x.length using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : x=[]
    · subst x;exact ⟨[],.nil _,rfl,by simp [lo,hi,level]⟩
    obtain ⟨a,b,k,p⟩ := select_pivot (lo x) x h
    obtain ⟨t,g⟩ := balance p (by rw [← k])
    obtain ⟨u,c,l,f⟩ := fill g
    have w := g.ne
    obtain ⟨v,m,j,s⟩ := ih b.length (by rw [← e,k];exact smaller w _) b rfl
    have q : u≠[] := size_ne w c.info.2.1
    have eq : mass u+lo v=lo x*(cap u+1) := by
      have := g.edge;rw [j,← c.info.1];omega
    have r := lower u v q
    have d : lo x≤lo (u++v) := by
      apply Classical.byContradiction;intro z
      have := Nat.mul_le_mul_right (cap u+1) (show lo (u++v)+1≤lo x by omega)
      omega
    have z := attach u v (lo x) 0 (by rw [s,← j];exact eq) f (by rw [s];exact g.tail)
    have := adjacent (u++v)
    exact ⟨u++v,by rw [k];exact c.join (m.le (Nat.zero_le _)),by omega,by omega⟩

end Nested
