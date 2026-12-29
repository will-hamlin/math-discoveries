import Std

/-! Counting injections and packing a bounded rectangle of observations
into one natural number. No decidability hypotheses on the game. -/
namespace Spokes

theorem count {p q : Nat} (f : Nat → Nat)
    (small : ∀ i, i<p → f i<q)
    (inj : ∀ i, i<p → ∀ j, j<p → f i=f j → i=j) : p≤q := by
  have n : ((List.range p).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j a b u h
    exact u (inj i (List.mem_range.mp a) j (List.mem_range.mp b) h)
  have sub : (List.range p).map f ⊆ List.range q := by
    intro z hz
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (small i (List.mem_range.mp a))
  simpa only [List.length_map,List.length_range] using n.length_le_of_subset sub

theorem duplicate (f : Nat → Nat) (b : Nat) (h : ∀ i, f i<b) :
    ∃ i j, i<j ∧ j≤b ∧ f i=f j := by
  apply Classical.byContradiction
  intro no
  have bad : b+1≤b := by
    apply count f (fun i _ => h i)
    intro i hi j hj e
    by_cases a : i<j
    · exact False.elim (no ⟨i,j,a,by omega,e⟩)
    by_cases c : j<i
    · exact False.elim (no ⟨j,i,c,by omega,e.symm⟩)
    omega
  omega

noncomputable def pack (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => 2*pack P n + (if @decide (P n) (Classical.propDecidable _) then 1 else 0)

theorem pack_lt (P : Nat → Prop) (n : Nat) : pack P n<2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    split <;> omega

theorem unpack {P Q : Nat → Prop} {n : Nat} (h : pack P n=pack Q n)
    (i : Nat) (hi : i<n) : P i ↔ Q i := by
  induction n with
  | zero => omega
  | succ n ih =>
    classical
    rw [pack,pack] at h
    simp only [decide_eq_true_eq] at h
    by_cases t : i=n
    · subst i
      split at h <;> split at h <;> first | omega | (simp_all)
    · apply ih _ (by omega)
      split at h <;> split at h <;> omega

theorem repeat_box (P : Nat → Nat → Nat → Prop) (u v : Nat) :
    ∃ a b, a<b ∧ b≤2^(u*v) ∧
      ∀ i, i<u → ∀ z, z<v → (P a i z ↔ P b i z) := by
  let digit := fun t x => P t (x/v) (x%v)
  obtain ⟨a,b,h,l,e⟩ := duplicate (fun t => pack (digit t) (u*v)) _
    (fun _ => pack_lt _ _)
  refine ⟨a,b,h,l,?_⟩
  intro i hi z hz
  have x : i*v+z < u*v := by
    have y := Nat.mul_le_mul_right v hi
    rw [Nat.succ_mul] at y
    omega
  have d := unpack e _ x
  simpa only [digit,Nat.mul_comm i v,Nat.mul_add_mod,Nat.mod_eq_of_lt hz,
    Nat.mul_add_div (by omega : 0<v),Nat.div_eq_of_lt hz,Nat.add_zero] using d

end Spokes
