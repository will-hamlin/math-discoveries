import Counting

/-! Count groups of distinct positive sizes without a sorting assumption. -/
namespace StoneValues
open Classical
noncomputable section
instance finiteIndices (n : Nat) : Covered (Fin n) where
  nodes := List.finRange n
  all := List.mem_finRange

variable {n d : Nat} {P : SetOf (Fin n)} {w : Fin n → Nat}

theorem large (a : size P=d+1) (b : ∀ i, P i → 0<w i)
    (inj : ∀ i j, P i → P j → w i=w j → i=j) :
    ∃ i, P i ∧ d+1≤w i := by
  apply byContradiction
  intro none
  let xs := (elems P).map (fun i => w i-1)
  have clean' : xs.Nodup := by
    apply List.pairwise_map.mpr
    refine (clean P).imp_of_mem ?_
    intro i j hi hj u eq
    have ai := inside.mp hi
    have aj := inside.mp hj
    exact u (inj i j ai aj (by have := b i ai; have := b j aj; omega))
  have bound : xs ⊆ List.range d := by
    intro i e
    obtain ⟨j,l,rfl⟩ := List.mem_map.mp e
    have h := inside.mp l
    have u := b j h
    have z : ¬ d+1≤w j := fun t => none ⟨j,h,t⟩
    exact List.mem_range.mpr (by omega)
  have k := clean'.length_le_of_subset bound
  simp only [xs,List.length_map,List.length_range] at k
  unfold size at a
  omega

theorem remove_size {i : Fin n} (h : P i) :
    size P=size (fun j => P j ∧ j≠i)+1 := by
  have e : P=fun j => (P j ∧ j≠i) ∨ j=i := by
    funext j
    by_cases t : j=i
    · subst j; simp [h]
    · simp [t]
  exact (congrArg size e).trans (plus _ (fun b => b.2 rfl))

variable {V : Type} [Covered V]

/-- A group with parameter w has one head and w further vertices. -/
theorem packing (belongs : Fin n → SetOf V) (w : Fin n → Nat)
    (count : ∀ i, size (belongs i)=1+w i)
    (disjoint : ∀ i j v, belongs i v → belongs j v → i=j)
    (P : SetOf (Fin n)) (a : size P=d) (b : ∀ i, P i → 0<w i)
    (inj : ∀ i j, P i → P j → w i=w j → i=j) :
    d*(d+3)≤2*size (fun v => ∃ i, P i ∧ belongs i v) := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    obtain ⟨i,t,l⟩ := large a b inj
    let Q := fun j => P j ∧ j≠i
    have h : size Q=d := by
      have k : size P=size Q+1 := remove_size t
      omega
    have u := ih Q h (fun j hj => b _ hj.1)
      (fun j k hj hk => inj j k hj.1 hk.1)
    have eq :
        size (fun v => ∃ j, P j ∧ belongs j v)=
        size (fun v => ∃ j, Q j ∧ belongs j v)+size (belongs i) := by
      apply add
      · rintro v ⟨j,e,x⟩ y
        exact e.2 (disjoint _ _ _ x y)
      · intro v
        constructor
        · rintro ⟨j,p,m⟩
          by_cases z : j=i
          · exact .inr (z ▸ m)
          · exact .inl ⟨j,⟨p,z⟩,m⟩
        · rintro (⟨j,r,y⟩|e)
          · exact ⟨j,r.1,y⟩
          · exact ⟨i,t,e⟩
    rw [eq,count]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at *
    omega

end
end StoneValues
