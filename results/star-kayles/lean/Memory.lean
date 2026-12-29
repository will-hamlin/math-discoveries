import Play

/-! Finitely many Boolean observations on the natural numbers have a
common unbounded subset on which they are all constant. -/
namespace StarKayles

def Unbounded (S : Nat → Prop) := ∀ n, ∃ m, n≤m ∧ S m

theorem choose_bit {S : Nat → Prop} (inf : Unbounded S) (P : Nat → Prop) :
    ∃ T, Unbounded T ∧ (∀ i, T i → S i) ∧ ∀ i j, T i → T j → (P i ↔ P j) := by
  by_cases h : Unbounded (fun n => S n ∧ P n)
  · exact ⟨_,h,fun _ u => u.1,fun i j u v => iff_of_true u.2 v.2⟩
  · have b : ∃ k, ∀ i, k≤i → S i → ¬P i := by
      apply Classical.byContradiction
      intro f
      apply h
      intro n
      apply Classical.byContradiction
      exact fun a => f ⟨n,fun i le s p => a ⟨i,le,s,p⟩⟩
    obtain ⟨k,hk⟩ := b
    refine ⟨fun i => k≤i ∧ S i,?_,fun _ u => u.2,?_⟩
    · intro n
      obtain ⟨m,le,s⟩ := inf (n+k)
      exact ⟨m,by omega,by omega,s⟩
    · intro i j u v
      exact iff_of_false (hk _ u.1 u.2) (hk _ v.1 v.2)

def Homogeneous (P : Nat → Nat → Prop) (k : Nat) (S : Nat → Prop) : Prop :=
  ∀ i j, S i → S j → ∀ u, u<k → (P i u ↔ P j u)

theorem choose_many {S : Nat → Prop} (inf : Unbounded S)
    (P : Nat → Nat → Prop) (k : Nat) :
    ∃ T, Unbounded T ∧ (∀ i, T i → S i) ∧ Homogeneous P k T := by
  induction k with
  | zero => exact ⟨S,inf,fun _ h => h,fun _ _ _ _ u h => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨U,hu,us,h⟩ := ih
    obtain ⟨T,ht,tu,w⟩ := choose_bit hu (fun i => P i k)
    refine ⟨T,ht,fun i e => us i (tu i e),?_⟩
    intro i j f g u z
    by_cases l : u=k
    · exact l.symm ▸ w i j f g
    · exact h i j (tu i f) (tu j g) u (by omega)

/-- Encode a bounded triple with ordinary mixed radices. -/
theorem choose_cube {S : Nat → Prop} (inf : Unbounded S)
    (P : Nat → Nat → Nat → Nat → Prop) (a b c : Nat) :
    ∃ T, Unbounded T ∧ (∀ i, T i → S i) ∧
      ∀ i j, T i → T j → ∀ x, x<a → ∀ y, y<b → ∀ z, z<c → (P i x y z ↔ P j x y z) := by
  have encode {r s t : Nat} (hs : s<t) :
      (s+r*t)/t=r ∧ (s+r*t)%t=s ∧ s+r*t<(r+1)*t := by
    rw [Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hs,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs,Nat.succ_mul]
    omega
  obtain ⟨T,ht,ts,h⟩ := choose_many inf
    (fun i u => P i (u/c/b) (u/c%b) (u%c)) (a*b*c)
  refine ⟨T,ht,ts,?_⟩
  intro i j u v x hx y hy z hz
  obtain ⟨e,f,g⟩ := encode (r:=x) hy
  obtain ⟨l,m,n⟩ := encode (r:=y+x*b) hz
  have r : y+x*b < a*b := Nat.lt_of_lt_of_le g (Nat.mul_le_mul_right _ hx)
  have d := h i j u v _ (Nat.lt_of_lt_of_le n (Nat.mul_le_mul_right _ r))
  simpa only [l,m,e,f] using d

end StarKayles
