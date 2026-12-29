import Labels

/-! A tree for every positive value, with one opening of each
intermediate value at least two. -/
namespace StoneValues.Trees
open Graph Node Classical
noncomputable section

def stairs (k : Nat) (i : Fin (k-1)) := i.val+1
def tree (k l : Nat) := link l (stairs k)

theorem length_lt {k l : Nat} (e : k<l) (i : Fin (k-1)) : stairs k i<l := by
  unfold stairs
  omega

theorem library {k l : Nat} (a : 0<k) (b : k<l) : (tree k l).value=k := by
  refine prescribed l (stairs k) (by omega) (length_lt b) k b a ?_ ?_
  · intro i
    unfold stairs
    omega
  · intro v h u
    refine ⟨⟨v-1,by omega⟩,?_⟩
    simp only [stairs]
    omega

theorem unique_branch {k l z : Nat} (b : k<l) (d : 2≤z) (u : z<k)
    (x : Node l (stairs k)) :
    (tree k l).score (single x)=z ↔ x=branch ⟨z-1,by omega⟩ := by
  have t : 2≤l := by omega
  unfold tree
  cases x with
  | hub =>
    have m := center l (stairs k)
    exact ⟨fun h => by omega,fun h => by cases h⟩
  | sun i => simp [opening_direct _ i t]; omega
  | branch i =>
    rw [opening_branch _ _ i (length_lt b i),branch.injEq,Fin.ext_iff]
    simp only [stairs]
    omega
  | tip i j =>
    rw [opening_tip _ _ _ _ t]
    constructor
    · intro e; split at e <;> omega
    · intro e; cases e

def part (l k m : Nat) : SetOf (Node l (stairs k))
  | hub | sun _ => True
  | branch i | tip i _ => i.val<m

theorem sun_count (l k : Nat) : size (part l k 0)=1+l := by
  let sunset : SetOf (Node l (stairs k)) := fun x => ∃ i, sun i=x
  have f : size sunset=l := named (fun i => sun i)
    (by intro i j h; cases h; rfl) (fun _ => Iff.rfl)
  have e : size (part l k 0)=size (fun x : Node l (stairs k) => x=hub)+size sunset := by
    apply add
    · rintro _ rfl ⟨i,a⟩
      contradiction
    · intro x; cases x <;> simp [part,sunset]
  rw [e,f,unit]

theorem next_arm (l k m : Nat) (h : m<k-1) :
    size (part l k (m+1))=size (part l k m)+(1+(m+1)) := by
  let i : Fin (k-1) := ⟨m,h⟩
  let leaves : SetOf (Node l (stairs k)) := fun x => ∃ j, tip i j=x
  have f : size leaves=m+1 := named (fun j => tip i j)
    (by intro j b u; cases u; rfl) (fun _ => Iff.rfl)
  let sites := fun x : Node l (stairs k) => x=branch i ∨ leaves x
  have c : size sites=1+(m+1) := by
    have u : size sites=size (fun x : Node l (stairs k) => x=branch i)+size leaves := by
      apply add _ (fun _ => Iff.rfl)
      rintro _ rfl ⟨j,a⟩
      contradiction
    rw [u,unit,f]
  rw [←c]
  apply add
  · rintro x p (rfl|⟨j,rfl⟩) <;> simp [part,i] at p
  · intro x
    cases x with
    | hub | sun => simp [part]
    | branch j =>
      simp only [part,sites,leaves,reduceCtorEq,branch.injEq,Fin.ext_iff,i]
      simp
      omega
    | tip j z =>
      by_cases a : j=i
      · subst j; simp [part,sites,leaves,i]
      · simp [part,sites,leaves,Ne.symm a]
        have : j.val≠m := fun e => a (Fin.ext e)
        omega

theorem count_steps (l k m : Nat) (h : m≤k-1) :
    2*size (part l k m)=2*(1+l)+m*(m+3) := by
  induction m with
  | zero => simp [sun_count]
  | succ m ih =>
    rw [next_arm l k m (by omega),Nat.mul_add,ih (by omega)]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

theorem order (l k : Nat) :
    2*size (fun _ : Node l (stairs k) => True)=2*(1+l)+(k-1)*(k-1+3) := by
  have e : part l k (k-1)=fun _ => True := by
    funext v; cases v <;> simp [part]
  exact e ▸ count_steps l k (k-1) (Nat.le_refl _)

theorem triangular (k : Nat) (h : 0<k) :
    2*size (fun _ : Node (k+1) (stairs k) => True)=(k+1)*(k+2) := by
  rw [order]
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.mul_one]
    omega

end
end StoneValues.Trees
