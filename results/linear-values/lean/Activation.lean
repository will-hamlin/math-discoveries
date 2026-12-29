import Module

/-! What is visible after playing at least one selector? -/
namespace StoneValues.Linear.Data
open Classical Graph
noncomputable section
variable {t b d m k : Nat} {M : Data t b d}
variable {p q : SetOf (Board t b d)} {i j : Fin t}

theorem no_a (a : p (pickA i)) (j : Fin t) : ¬M.E.Hidden p (pickA j) := by
  intro u
  by_cases e : j=i
  · exact u.1 (e ▸ a)
  · exact u.2 ⟨_,a,e⟩

theorem no_d {y : Fin d} (a : p (bank y)) (z : Fin d) : ¬M.E.Hidden p (bank z) := by
  intro u
  by_cases e : z=y
  · exact u.1 (e ▸ a)
  · exact u.2 ⟨_,a,e⟩

theorem in_pool (a : p (pickA i)) {x : Fin b} (h : M.E.Hidden p (pool x)) : M.H i x :=
  byContradiction (fun c => h.2 ⟨_,a,c⟩)

theorem in_bank (a : p (pickA i)) {y : Fin d} (h : M.E.Hidden p (bank y)) : M.R i y :=
  byContradiction (fun c => h.2 ⟨_,a,c⟩)

theorem b_free (a : p (pickA i)) {x : Fin b} (e : ¬M.H i x) (u : ¬p (pool x)) :
    M.E.Free p (pool x) := by
  refine ⟨⟨u,_,a,e⟩,?_⟩
  rintro (j|(_|_)) h
  · exact no_a a j
  · exact False.elim h
  · exact False.elim h

theorem d_free (a : p (pickA i)) {y : Fin d} (l : p (bank y)) {z : Fin d} (u : ¬p (bank z)) :
    M.E.Free p (bank z) := by
  have e : z≠y := fun f => u (f ▸ l)
  refine ⟨⟨u,_,l,e⟩,?_⟩
  rintro (j|(_|w)) h
  · exact no_a a j
  · exact False.elim h
  · exact no_d l w

theorem near (g : M.Good m k) (a : p (pickA i)) : M.E.Near p := by
  rintro (j|(x|y)) h
  · exact (no_a a j h).elim
  · obtain ⟨j,u⟩ := g.pool_live x
    have e : ¬p (pickA j) := fun t => h.2 ⟨_,t,u⟩
    exact ⟨_,(ready_or_hidden e).resolve_right (no_a a _),u⟩
  · obtain ⟨j,u⟩ := g.bank_live y
    have e : ¬p (pickA j) := fun t => h.2 ⟨_,t,u⟩
    exact ⟨_,(ready_or_hidden e).resolve_right (no_a a _),u⟩

theorem both (a : p (pickA i)) {y : Fin d} (l : p (bank y)) :
    size (M.E.Hidden p)≤size (M.H i) := by
  rw [←sizeB t d]
  apply monotone
  rintro (j|(x|z)) h
  · exact (no_a a j h).elim
  · exact ⟨x,in_pool a h,rfl⟩
  · exact (no_d l z h).elim

theorem two_a (a : p (pickA i)) (b' : p (pickA j)) :
    size (M.E.Hidden p)≤size (meet (M.H i) (M.H j))+size (meet (M.R i) (M.R j)) := by
  rw [←splitBD t]
  apply monotone
  rintro (l|(x|y)) h
  · exact (no_a a l h).elim
  · exact .inl ⟨x,⟨in_pool a h,in_pool b' h⟩,rfl⟩
  · exact .inr ⟨y,⟨in_bank a h,in_bank b' h⟩,rfl⟩

theorem visible (M : Data t b d) (i : Fin t) :
    sub (Bs (fun x => ¬M.H i x)) (M.E.Free (single (pickA i))) := by
  rintro _ ⟨x,u,rfl⟩
  exact b_free (i:=i) (p:=single (pickA i)) rfl u (by simp [single,pool,pickA])

theorem held (s : M.E.Move (single (pickA i)) q) :
    (∀ x, M.H i x → ¬q (pool x)) ∧ (∀ y, M.R i y → ¬q (bank y)) := by
  constructor
  · intro x h
    apply untouched s
    refine ⟨by simp [pool,pickA,single],?_⟩
    rintro ⟨_,(e : _=pickA i),a⟩
    subst_vars
    exact a h
  · intro y h
    apply untouched s
    refine ⟨by simp [bank,pickA,single],?_⟩
    rintro ⟨_,(e : _=pickA i),a⟩
    subst_vars
    exact a h

end
end StoneValues.Linear.Data
