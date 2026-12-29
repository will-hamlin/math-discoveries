import Cases

/-! The linear term in the lower bound. A large opening value needs
the direct leaves, a one-tip branch, and at least k-3 distinct
branch sizes of two or more. -/
namespace StoneValues.Trees
open Classical Graph Node
noncomputable section

variable {n l k d : Nat} {w : Fin n → Nat} {P : SetOf (Fin n)}

theorem count_one (twice : 2≤l) (positive : ∀ i, 0<w i)
    (v : (link l w).value=k) (u : 2≤k) : 0<times w 1 := by
  obtain ⟨x,e⟩ := named_value v (by omega : 1<k)
  cases x with
  | hub => have := center l w; omega
  | sun i => rw [opening_direct w i twice] at e; omega
  | branch i =>
    have := heads l w i
    unfold headValue at this
    have := positive i
    exact pos.mpr ⟨i,by omega⟩
  | tip i j =>
    rw [opening_tip l w i j twice] at e
    exact pos.mpr ⟨i,by split at e <;> omega⟩

theorem requirements (positive : ∀ i, 0<w i)
    (v : (link l w).value=k) (u : 4≤k) :
    (2≤l ∧ 1≤times w 1 ∨ l=1 ∧ 3≤times w 1) ∧
    ∃ P : SetOf (Fin n), size P=k-3 ∧ (∀ i, P i → 2≤w i) ∧
      ∀ i j, P i → P j → w i=w j → i=j := by
  have e := sun_needed positive v (by omega)
  constructor
  · by_cases t : l=1
    · subst l; exact .inr ⟨rfl,(narrow positive v u).1⟩
    · exact .inl ⟨by omega,count_one (by omega) positive v (by omega)⟩
  · apply many_good l w v (fun i => 2≤w i)
    intro i wpos high avoid
    by_cases len : w i=1
    · by_cases t : l=1
      · subst l
        have f := narrow positive v u
        exact (avoid (((f.2.2 i len)).trans f.2.1.symm)).elim
      · rw [opening_branch _ _ i (by omega)] at high
        omega
    · omega

def groupNodes (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n)) (v : Node l w) :=
  ∃ i, P i ∧ arm i v

theorem nodes_count (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n)) :
    size (groupNodes l w P)=size P+size (released l w P) := by
  let tops : SetOf (Node l w) := fun v => ∃ i, P i ∧ v=branch i
  have s : size tops=size P := by
    have e : ((elems P).map (branch (l:=l) (w:=w))).Nodup := by
      apply List.pairwise_map.mpr
      exact (clean P).imp (fun u t => u (by cases t; rfl))
    rw [same e (by intro v; simp [tops,eq_comm]),List.length_map]
    rfl
  rw [←s]
  apply add
  · rintro v ⟨_,_,rfl⟩ ⟨_,_,_,f⟩
    contradiction
  · intro v
    constructor
    · rintro ⟨i,r,h|h⟩
      · exact .inl ⟨i,r,h⟩
      · exact .inr ⟨i,r,h⟩
    · rintro (⟨i,v,h⟩|⟨i,v,h⟩)
      · exact ⟨i,v,.inl h⟩
      · exact ⟨i,v,.inr h⟩

theorem weight_bound (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (h : size P=d) (above : ∀ i, P i → 2≤w i)
    (inj : ∀ i j, P i → P j → w i=w j → i=j) :
    d*(d+5)≤2*size (groupNodes l w P) := by
  let safe := fun i => if P i then w i-1 else 0
  let cells := fun i v => if P i then block l w i v else v=branch i
  have c (i) : size (cells i)=1+safe i := by
    by_cases s : P i
    · have t : cells i=block l w i := by funext v; simp [cells,s]
      rw [t,block_size]
      have := above i s
      simp only [safe,if_pos s]
      omega
    · have t : cells i=fun v => v=branch i := by funext v; simp [cells,s]
      rw [t,unit]
      simp [safe,s]
  have subcell (i v) (a : cells i v) : arm i v := by
    unfold cells at a
    split at a
    · exact .inr a
    · exact .inl a
  have y := packing cells safe c
    (fun i j v a b => distinct_arms _ _ _ (subcell i v a) (subcell j v b))
    P h (fun i e => by have := above i e; simp only [safe,if_pos e]; omega)
    (by
      intro i j e f eq
      apply inj _ _ e f
      simp only [safe,if_pos e,if_pos f] at eq
      have := above i e; have := above j f; omega)
  have r : (fun v => ∃ i, P i ∧ cells i v)=released l w P := by
    funext v
    apply propext
    constructor
    · rintro ⟨i,u,e⟩
      exact ⟨i,u,by simpa [cells,u] using e⟩
    · rintro ⟨i,u,e⟩
      exact ⟨i,u,by simpa [cells,u] using e⟩
  rw [r] at y
  rw [nodes_count,h]
  simp only [Nat.mul_add] at y ⊢
  omega

end
end StoneValues.Trees
