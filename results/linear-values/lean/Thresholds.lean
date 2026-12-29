import PerVertex

/-! Mark one vertex for every required opening score and sum binary thresholds. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} [Covered V]

def startsAt (G : Graph V) (x : V) := G.score (single x)

def markedAll (G : Graph V) (A : SetOf V) :=
  size A=G.value ∧ ∀ j, j<G.value → ∃ x, A x ∧ startsAt G x=j

theorem representatives (G : Graph V) : ∃ A, markedAll G A := by
  have h (i : Fin G.value) := (opening G).2 _ i.isLt
  let v := fun i => choose (h i)
  let A := fun x => ∃ i, v i=x
  have a (i) : startsAt G (v i)=i.val := choose_spec (h i)
  have t : one v := fun i j e => Fin.ext ((a i).symm.trans ((congrArg (startsAt G) e).trans (a j)))
  exact ⟨A,named v t (fun _ => Iff.rfl),fun j e => ⟨_,⟨⟨j,e⟩,rfl⟩,a ⟨j,e⟩⟩⟩

def level (n : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => level n l + @ite Nat (2^(l+1)≤n+1) (Classical.propDecidable _) 1 0

theorem controlled (n l : Nat) : 2^(level n l)≤n+1 := by
  induction l with
  | zero => simp [level]
  | succ l ih =>
    rw [level]
    split
    · next h =>
      have u : ∀ m, level n m≤m := by
        intro m
        induction m with
        | zero => simp [level]
        | succ m hi => rw [level]; split <;> omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (u l) 1)) h
    · exact ih

variable {G : Graph V} {A : SetOf V}

theorem enough (h : markedAll G A) (l : Nat) :
    size A≤size (fun x => A x ∧ 2^l≤startsAt G x+1)+2^l := by
  let t := 2^l
  have a (j : Fin (G.value-t)) : j.val+t<G.value := by omega
  have b (j) := h.2 _ (a j)
  let f := fun j => choose (b j)
  have p (j) : A (f j) ∧ startsAt G (f j)=j.val+t := choose_spec (b j)
  have u : one f := by
    intro i j e
    have w := (p i).2
    rw [e,(p j).2] at w
    exact Fin.ext (by omega)
  rw [h.1]
  apply Nat.sub_le_iff_le_add.mp
  exact at_least f u (fun j => ⟨(p j).1,by rw [(p j).2]; change t≤_; omega⟩)

theorem threshold_sum (h : markedAll G A) (l : Nat) :
    l*size A + 2 ≤ mass A (fun x => level (startsAt G x) l)+2*2^l := by
  induction l with
  | zero => simp [level,mass_const]
  | succ l ih =>
    have t := enough h (l+1)
    have d : mass A (fun x => level (startsAt G x) (l+1))=
        mass A (fun x => level (startsAt G x) l)+
          size (fun x => A x ∧ 2^(l+1)≤startsAt G x+1) := by
      simp only [level]
      rw [mass_add]
      exact congrArg _ (indicator A (fun x => 2^(l+1)≤startsAt G x+1))
    rw [d,Nat.succ_mul,Nat.pow_succ]
    rw [Nat.pow_succ] at t
    omega

theorem upper_level {n u r : Nat} (h : (n+1)^r≤2^u) (l : Nat) :
    r*level n l≤u := by
  have a := Nat.le_trans (Nat.pow_le_pow_left (controlled n l) r) h
  rw [←Nat.pow_mul,Nat.mul_comm] at a
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge a (Nat.pow_lt_pow_right (by decide) t))

end
end StoneValues.Linear.Wood
