import Pivot

namespace Nested
set_option maxHeartbeats 2200000

/-- Every proper initial segment fits at level r, with allowance q. -/
def Fits (r q : Nat) (x : Board) :=
  ∀ u v : Board,x=u++v → v≠[] → mass u≤q+r*cap u

/-- Remove t tokens from the most constrained colors first. The two
allowances track unused move capacity and unused level capacity. -/
theorem greedy (x : Board) (r t s q : Nat)
    (m : t≤mass x)
    (can : ∀ u v : Board,x=u++v → t≤s+cap u+mass v)
    (lim : ∀ u v : Board,x=u++v → v≠[] →
      mass u≤q+r*cap u+t ∧ mass u≤q+r*cap u+s+cap u) :
    ∃ y,Cut s x y ∧ mass y+t=mass x ∧ Fits r q y := by
  induction x generalizing t s q with
  | nil =>
    refine ⟨[],.nil _,by simp only [mass] at *;omega,?_⟩
    intro u v g e
    have := List.append_eq_nil_iff.mp g.symm;exact False.elim (e this.2)
  | cons i x ih =>
    obtain ⟨n,d⟩ := i
    let a := min t (min n (s+d+1))
    let p := q+r*(d+1)+a-n
    have h := can [(n,d)] x rfl
    simp only [mass,cap] at m h
    have h0 : a≤t ∧ a≤n ∧ a≤s+d+1 ∧ t-a≤mass x := by unfold a;omega
    obtain ⟨y,c,z,f⟩ := ih (t-a) (s+d+1-a) p h0.2.2.2
      (by
        intro u v g
        have l := can ((n,d)::u) v (by rw [g];rfl)
        rw [cap] at l;omega)
      (by
        intro u v g e
        have l := lim ((n,d)::u) v (by rw [g];rfl) e
        simp only [mass,cap,Nat.mul_add] at l
        unfold p
        rw [Nat.mul_add]
        omega)
    have c0 : Cut s ((n,d)::x) ((n-a,d)::y) :=
      .cons (by omega) (by omega) (c.le (by omega))
    refine ⟨_,c0,by rw [mass,mass];omega,?_⟩
    intro u v g e
    cases u with
    | nil => simp [mass,cap]
    | cons j u =>
      simp only [List.cons_append,List.cons.injEq] at g
      obtain ⟨rfl,g⟩ := g
      have v0 := f u v g e
      have h1 : x≠[] := by
        have := c.info
        rw [g,List.length_append] at this
        have := List.length_pos_iff.mpr e
        exact List.ne_nil_of_length_pos (by omega)
      have k := lim [(n,d)] x rfl h1
      simp only [mass,cap,Nat.add_zero] at k
      rw [mass,cap,Nat.mul_add]
      change n-a+mass u≤q+(r*(d+1)+r*cap u)
      unfold p at v0
      unfold a at *
      omega

theorem fill {a b : Board} {r t : Nat} (g : Ready r t a b) :
    ∃ u,Cut 0 a u ∧ mass u+t=mass a ∧ Fits r 0 u := by
  have e := g.edge
  rw [Nat.mul_add,Nat.mul_one] at e
  have l := g.tail
  apply greedy
  · omega
  · intro u v q
    by_cases h : v=[]
    · subst v;simp at q;subst a;have := g.limit;omega
    · have j := (g.partials u v q h).2
      rw [q,mass_add,cap_add,Nat.mul_add] at e
      omega
  · intro u v q h
    simpa using g.partials u v q h

end Nested
