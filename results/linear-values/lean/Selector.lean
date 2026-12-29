import Activation

/-! The score left by each selector is the number of its visible pool vertices. -/
namespace StoneValues.Linear.Data
open Classical Graph
noncomputable section
variable {t b d m k : Nat} {M : Data t b d}
variable {p q : SetOf (Board t b d)} {i j : Fin t}

theorem bank_spent (g : M.Good m k) (s : M.E.Move (single (pickA i)) q)
    {y : Fin d} (l : q (bank y)) : M.E.score q=left q := by
  have a := s.1 (pickA i) rfl
  have many : size (M.R i)≤size (M.E.Free q) := by
    rw [←sizeD t b]
    apply monotone
    rintro _ ⟨j,r,rfl⟩
    exact d_free a l ((held s).2 j r)
  exact full _ _ (near g a) (Nat.le_trans (both a l) (Nat.le_trans (g.plenty i) many))

theorem second_a (g : M.Good m k) (s : M.E.Move (single (pickA i)) q)
    (u : i≠j) (l : q (pickA j)) : M.E.score q=left q := by
  have a := s.1 (pickA i) rfl
  let Z := meet (M.H i) (M.H j)
  let T := fun x => M.H i x ∧ ¬Z x
  have sp : size (M.H i)=size Z+size T := split (fun x p => p.1)
  have newly : size T≤size (M.E.Free q) := by
    rw [←sizeB t d]
    apply monotone
    rintro _ ⟨x,⟨p,r⟩,rfl⟩
    exact b_free l (fun h => r ⟨p,h⟩) ((held s).1 x p)
  have small := g.overlaps i j u
  have hidden := two_a (M:=M) a l
  apply full _ _ (near g a)
  unfold Z at sp
  omega

theorem trigger (g : M.Good m k) (s : M.E.Move (single (pickA i)) q)
    (h : ¬sub (fresh (single (pickA i)) q) (Bs (fun x => ¬M.H i x))) :
    M.E.score q=left q := by
  apply byContradiction; intro no
  apply h
  rintro (j|(x|y)) ⟨u,v⟩
  · have ne : i≠j := fun e => v (congrArg pickA e.symm)
    exact (no (second_a g s ne u)).elim
  · exact ⟨x,fun e => (held s).1 x e u,rfl⟩
  · exact (no (bank_spent g s u)).elim

theorem selector (g : M.Good m k) (i : Fin t) :
    M.E.score (single (pickA i))=m+i.val := by
  let A := Bs (t:=t) (d:=d) (fun x => ¬M.H i x)
  have num : size A=m+i.val := by
    unfold A; rw [sizeB]
    have := g.count i
    have := complement (M.H i)
    omega
  rw [←num]
  apply quiet _ _ _ (visible M i)
  intro q s h
  rw [trigger g s h,num]
  apply Nat.lt_of_lt_of_le (g.leave i)
  rw [←splitBD t]
  apply monotone
  rintro _ (⟨x,r,rfl⟩|⟨y,r,rfl⟩)
  · exact (held s).1 x r
  · exact (held s).2 y r

theorem pool_zero (g : M.Good m k) (x : Fin b) : M.E.score (single (pool x))=0 := by
  apply (rule _ _).unique
  refine ⟨?_,fun _ t => by omega⟩
  rintro ⟨q,s,v⟩
  have act : ∃ i, q (pickA i) := by
    obtain ⟨u,e,h⟩ := step_exists s
    obtain ⟨_,_,(a : _=pool x),l⟩ := s.2.2 u e h
    subst_vars
    rcases u with i|(_|_)
    · exact ⟨i,e⟩
    · exact False.elim l
    · exact False.elim l
  obtain ⟨i,a⟩ := act
  have oneMore : ∃ y, ¬M.H i y ∧ y≠x := by
    apply byContradiction; intro no
    have w : size (fun y => ¬M.H i y)≤1 := by
      rw [←unit x]
      exact monotone (fun y t => byContradiction (fun e => no ⟨y,t,e⟩))
    have := g.many; have := g.count i; have := complement (M.H i); omega
  obtain ⟨y,r,u⟩ := oneMore
  have e : ¬q (pool y) := by
    intro e
    obtain ⟨_,_,(c : _=pool x),l⟩ := s.2.2 _ e (by simp [pool,single,u])
    subst_vars
    exact l
  have z := free_bound M.E q
  have w : 0<size (M.E.Free q) := pos.mpr ⟨pool y,b_free a r e⟩
  omega

end
end StoneValues.Linear.Data
