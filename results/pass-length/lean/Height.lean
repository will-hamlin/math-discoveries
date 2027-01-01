import Transfer

namespace Pass.Arena
open Seven.Clock
set_option maxHeartbeats 1200000
variable {α : Type} (A : Arena α)

theorem dead (x : α) (h : A.rank x=0) : ¬ A.active x := by
  rintro ⟨y,e⟩
  have := A.down x y e
  omega

theorem first (x : α) (h : A.rank x≤1) : A.pairs x 0 ∧ A.shifts x 1 := by
  by_cases l : A.active x
  case neg => exact A.passive x l 0
  have low : ∀ y,A.joint x y ∨ A.alone x y → ¬A.active y := by
    intro y e
    have := A.down _ _ e
    exact A.dead _ (by omega)
  have a : A.D x 0=1 := by
    have s : ∀ j, A.opt x 0 j → j=0 := by
      rintro j (⟨_,u,_⟩ | ⟨y,r,g | ⟨_,u,_⟩⟩ | ⟨y,r,g⟩)
      · omega
      · exact g.symm.trans (A.still y (low y (.inl r)) 0)
      · omega
      · exact g.symm.trans (A.still y (low y (.inr r)) 0)
    have n : ∃ j,A.opt x 0 j := by
      obtain ⟨y,e|e⟩ := l
      · exact ⟨_,.inr (.inl ⟨y,e,.inl rfl⟩)⟩
      · exact ⟨_,.inr (.inr ⟨y,e,rfl⟩)⟩
    obtain ⟨k,g,z⟩ := chosen (A.law x 0) n
    rw [z,s k g.1]
  obtain ⟨u,hu⟩ := A.ext_best x 0 l
  obtain ⟨v,hv⟩ := A.ext_best x 1 l
  have u0 : u=0 ∨ u=1 := by
    rcases hu.1 with ⟨y,g,rfl⟩ | ⟨y,g,rfl⟩
    · left; unfold duo; rw [A.still _ (low y (.inl g)),A.still _ (low y (.inl g))]; rfl
    · exact .inr (A.still _ (low y (.inr g)) _)
  have v2 : v=2 := by
    rcases hv.1 with ⟨y,g,rfl⟩ | ⟨y,g,rfl⟩
    · unfold duo; rw [A.still _ (low y (.inl g)),A.still _ (low y (.inl g))]; rfl
    · exact A.still _ (low y (.inr g)) _
  have q := A.advance x 0 u hu (fun y g => (A.passive y (low y (.inl g)) 0).1)
    (fun y g => (A.passive y (low y (.inr g)) 0).2)
  have b : A.D x 1=better (A.D x 0) u+1 := A.recur _ _ _ hu
  have c : A.D x 2=better (A.D x 1) v+1 := A.recur _ _ _ hv
  have d : A.D x 3=better (A.D x 2) (u+2)+1 := A.recur _ _ _ q
  have c3 : A.D x 2=3 := by
    rcases u0 with rfl|rfl <;> rw [c,b,v2,a] <;> rfl
  have e : A.D x 3=A.D x 1+2 := by
    rw [d,c3,b,a,show better 3 (u+2)=better 1 u+2 from same_plus 1 u]
  refine ⟨?_,e⟩
  change better (A.D x 2) (A.D x 3) = better (A.D x 0) (A.D x 1)+2
  rw [e,c3,a]; exact same_plus _ _

theorem window (x : α) (m : Nat) (h : A.rank x≤m+1) :
    A.pairs x m ∧ A.shifts x (m+1) := by
  induction e : A.rank x using Nat.strongRecOn generalizing x m with
  | ind j ih =>
    cases m with
    | zero => exact A.first x (by omega)
    | succ m =>
      have child : ∀ y,A.joint x y ∨ A.alone x y → A.rank y < j := by
        intro y q; have := A.down _ _ q; omega
      apply A.transfer x m
      · intro y q
        have k := child y (.inl q)
        exact ⟨(ih _ k y m (by omega) rfl).1,(ih _ k y (m+1) (by omega) rfl).1⟩
      · intro y q
        have k := child y (.inr q)
        have z := ih _ k y m (by omega) rfl
        exact ⟨.inr z.1,z.2,(ih _ k y (m+1) (by omega) rfl).2⟩

theorem period (x : α) (n : Nat) (h : A.rank x ≤ n) :
    A.D x (n+2)=A.D x n+2 := by
  cases n with
  | zero =>
    have := A.dead x (by omega)
    rw [A.still x this,A.still x this]
  | succ m => exact (A.window x m h).2

theorem outcome (x : α) (n : Nat) (h : A.rank x≤n+1) :
    A.D x (n+2)%2=A.D x n%2 := by
  have s := (A.window x n h).1
  by_cases e : A.D x (n+2)%2=0
  · have t := A.recover x n s e
    unfold shifts at t; omega
  by_cases l : A.D x n%2=0
  · have u : A.D x (n+1)%2=1 := by
      by_cases v : A.D x (n+1)%2=0
      · have := (A.law x (n+1)).delay v _ (.inl ⟨n,rfl,rfl⟩); omega
      · omega
    have r : A.D x (n+3)=A.D x (n+1)+2 := A.period x (n+1) h
    have v : A.D x (n+3)%2=1 := by omega
    unfold pairs duo at s
    rw [eo l u,oo (show A.D x (n+2)%2=1 by omega) v] at s
    omega
  omega

end Pass.Arena
