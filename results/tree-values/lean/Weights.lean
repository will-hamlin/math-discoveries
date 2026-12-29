import Floor

/-! Branch weights can be represented by a list when they are
distinct. In the equality case they run from one through k-2. -/
namespace StoneValues.Trees
open Classical Graph Node
noncomputable section
variable {n l d k : Nat} {w : Fin n → Nat} {P : SetOf (Fin n)} {xs : List Nat}

def Unique (w : Fin n → Nat) := ∀ i j, w i=w j → i=j

theorem filled (s : size P=d) (low : ∀ i, P i → 2≤w i)
    (high : ∀ i, P i → w i≤d+1)
    (inj : ∀ i j, P i → P j → w i=w j → i=j)
    (x : Nat) (a : 2≤x) (b : x≤d+1) : ∃ i, P i ∧ w i=x := by
  let l := (elems P).map (fun i => w i-2)
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    refine (clean P).imp_of_mem ?_
    intro i j e f z same
    have u := inside.mp e
    have t := inside.mp f
    exact z (inj i j u t (by have := low _ u; have := low _ t; omega))
  have subl : l ⊆ List.range d := by
    intro v r
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp r
    have := high i (inside.mp u)
    have := low i (inside.mp u)
    exact List.mem_range.mpr (by omega)
  have e : x-2 ∈ l := by
    apply byContradiction
    intro no
    have h := List.nodup_cons.mpr ⟨no,nd⟩
    have lim := h.length_le_of_subset (l₂:=List.range d)
      (by intro v r; rcases List.mem_cons.mp r with rfl|u
          · exact List.mem_range.mpr (by omega)
          · exact subl u)
    simp only [List.length_cons,List.length_range,l,List.length_map] at lim
    unfold size at s
    omega
  obtain ⟨i,t,v⟩ := List.mem_map.mp e
  exact ⟨i,inside.mp t,by have := low i (inside.mp t); omega⟩

theorem exact_shape (positive : ∀ i, 0<w i) (v : (link l w).value=k)
    (h : 4≤k) (bound : 2*vertices l w=k*(k-1)+4) :
    l=2 ∧ Unique w ∧ ∀ z, (∃ i, w i=z) ↔ 1≤z ∧ z≤k-2 := by
  obtain ⟨a,b,Q,s,e,r,inj⟩ := (formula positive v h).2 bound
  have one : 0<size (fun i => w i=1) := show 0<times w 1 by omega
  refine ⟨a,?_,?_⟩
  · intro i j y
    by_cases t : 2≤w i
    · exact inj i j ((e i).mpr t) ((e j).mpr (by omega)) y
    have := positive i
    apply byContradiction
    intro no
    have u : [i,j].Nodup := by simp [no]
    have p : [i,j] ⊆ elems (fun i => w i=1) := by
      intro x z
      rw [inside]
      simp at z
      rcases z with rfl|rfl <;> omega
    have m := u.length_le_of_subset p
    change 2≤times w 1 at m
    omega
  · intro z
    constructor
    · rintro ⟨i,rfl⟩
      have := positive i
      by_cases f : 2≤w i
      · exact ⟨positive i,r _ ((e _).mpr f)⟩
      · omega
    · rintro ⟨u,t⟩
      by_cases f : z=1
      · subst z; exact pos.mp one
      obtain ⟨i,_,q⟩ := filled s (fun i => (e i).mp)
        (fun i p => by have := r i p; omega) inj z (by omega) (by omega)
      exact ⟨i,q⟩

def Names (w : Fin n → Nat) (P : SetOf (Fin n)) (xs : List Nat) :=
  xs.Nodup ∧ ∀ z, z ∈ xs ↔ ∃ i, P i ∧ w i=z

theorem amount (u : Unique w) (h : Names w P xs) (l : Nat) :
    size (released l w P)=xs.sum := by
  induction xs generalizing P with
  | nil =>
    simp only [List.sum_nil]
    apply zero.mpr
    rintro v ⟨i,d,_⟩
    exact List.not_mem_nil ((h.2 _).mpr ⟨i,d,rfl⟩)
  | cons a xs ih =>
    obtain ⟨i,t,hi⟩ := (h.2 a).mp (List.mem_cons_self)
    let Q := fun j => P j ∧ j≠i
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h.1
    have next : Names w Q xs := by
      refine ⟨nd,?_⟩
      intro z
      constructor
      · intro m
        obtain ⟨j,d,e⟩ := (h.2 z).mp (List.mem_cons.mpr (.inr m))
        refine ⟨j,⟨d,?_⟩,e⟩
        rintro rfl
        exact no ((e.symm.trans hi) ▸ m)
      · rintro ⟨j,⟨d,e⟩,f⟩
        exact (List.mem_cons.mp ((h.2 _).mpr ⟨j,d,f⟩)).resolve_left
          (fun g => e (u j i (f.trans (g.trans hi.symm))))
    have eq : size (released l w P)=size (block l w i)+size (released l w Q) := by
      apply add
      · rintro v ⟨b,rfl⟩ ⟨j,g,⟨c,r⟩⟩
        cases r; exact g.2 rfl
      · intro v
        constructor
        · rintro ⟨j,d,f⟩
          by_cases e : j=i
          · exact .inl (e ▸ f)
          · exact .inr ⟨j,⟨d,e⟩,f⟩
        · rintro (f|⟨j,d,f⟩)
          · exact ⟨i,t,f⟩
          · exact ⟨j,d.1,f⟩
    rw [eq,block_size,hi,ih next,List.sum_cons]

end
end StoneValues.Trees
