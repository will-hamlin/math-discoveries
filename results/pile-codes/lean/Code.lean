import Pair

/-! Reading a selection by its game value. The empty selection is
included only in the correspondence, never in the legal moves. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def Spread : List Nat → Prop
  | [] => True
  | n::x => x.sum<n ∧ Spread x

theorem head_bit (s : x.sum<n) (p : Pick x y) (a : n=m ∨ n=m+1) :
    g (m::y)/2=g y :=
  halve y m (by have := within p; omega)

theorem small (s : Spread x) (p : Pick x y) : g y<2^x.length := by
  induction x generalizing y with
  | nil =>
    rcases p with rfl | t
    · simp [empty]
    · cases t
  | cons n x ih =>
    rw [Spread] at s
    obtain ⟨m,z,rfl,l,d⟩ := pick_cases p
    have b := head_bit s.1 l d
    have c := ih s.2 l
    rw [List.length_cons,Nat.pow_succ]; omega

theorem unique (s : Spread x) (p : Pick x y) (q : Pick x z) (e : g y=g z) : y=z := by
  induction x generalizing y z with
  | nil =>
    rcases p with rfl | t
    · rcases q with rfl|u
      · rfl
      · cases u
    · cases t
  | cons n x ih =>
    rw [Spread] at s
    obtain ⟨i,a,rfl,l,d⟩ := pick_cases p
    obtain ⟨j,b,rfl,r,u⟩ := pick_cases q
    have f := head_bit s.1 l d
    have h := head_bit s.1 r u
    have t := ih s.2 l r (by omega)
    subst b
    have v := straight a i
    have w := straight a j
    have m : i=j := by
      rcases d with m|m <;> rcases u with p|p
      · omega
      · rw [show i=j+1 by omega] at e; exact False.elim (w e.symm)
      · rw [show j=i+1 by omega] at e; exact False.elim (v e)
      · omega
    rw [m]

theorem onto (s : Spread x) (k₁ : k<2^x.length) : ∃ y, Pick x y ∧ g y=k := by
  induction x generalizing k with
  | nil =>
    simp at k₁
    exact ⟨[],.inl rfl,by rw [empty]; omega⟩
  | cons n x ih =>
    rw [Spread] at s
    rw [List.length_cons,Nat.pow_succ] at k₁
    obtain ⟨y,p,e⟩ := ih s.2 (k:=k/2) (by omega)
    have u := within p
    cases n with
    | zero => omega
    | succ n =>
      have a := pair y n (by omega)
      by_cases h : g (n::y)=k
      · exact ⟨n::y,pick_cons.mpr ⟨p,.inr rfl⟩,h⟩
      · exact ⟨(n+1)::y,pick_cons.mpr ⟨p,.inl rfl⟩,by omega⟩

theorem bijection (s : Spread x) (k₁ : k<2^x.length) :
    ∃ y, (Pick x y ∧ g y=k) ∧ ∀ z, Pick x z → g z=k → z=y := by
  obtain ⟨y,p,t⟩ := onto s k₁
  exact ⟨y,⟨p,t⟩,fun _ u e => unique s u p (e.trans t.symm)⟩

end
end PileCodes
