import Nim

namespace Pass.Nim
open Seven.Clock
set_option maxHeartbeats 1000000

theorem put {x y : Piles} (k : Nat) (h : x.Perm y) : (pile k x).Perm (pile k y) := by
  cases k with
  | zero => exact h
  | succ k => exact .cons _ h

theorem exchange (i j : Nat) (x : Piles) :
    (pile i (pile j x)).Perm (pile j (pile i x)) := by
  cases i <;> cases j <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

def matchMoves (a b : List Piles) := ∀ z ∈ a, ∃ w ∈ b,z.Perm w

theorem match_perm {x y : Piles} (h : x.Perm y) :
    matchMoves (one x) (one y) ∧ matchMoves (two x) (two y) := by
  induction h with
  | nil => simp [matchMoves,one,two]
  | cons i h ih =>
    constructor
    · intro z m
      simp only [one,List.mem_cons,List.mem_map] at m ⊢
      rcases m with rfl|⟨u,q,rfl⟩
      · exact ⟨_,.inl rfl,put i h⟩
      · obtain ⟨v,g,l⟩ := ih.1 _ q
        exact ⟨_,.inr ⟨v,g,rfl⟩,.cons i l⟩
    · intro z m
      simp only [two,List.mem_append,List.mem_map] at m ⊢
      rcases m with ⟨u,q,rfl⟩|⟨u,q,rfl⟩
      · obtain ⟨v,g,l⟩ := ih.1 _ q
        exact ⟨_,.inl ⟨v,g,rfl⟩,put i l⟩
      · obtain ⟨v,g,l⟩ := ih.2 _ q
        exact ⟨_,.inr ⟨v,g,rfl⟩,.cons i l⟩
  | swap i j x =>
    constructor
    · intro z m
      simp only [one,List.mem_cons,List.mem_map] at m ⊢
      rcases m with rfl|⟨u,rfl|⟨v,a,rfl⟩,rfl⟩
      · exact ⟨_,.inr ⟨_,.inl rfl,rfl⟩,exchange j (i+1) x⟩
      · exact ⟨_,.inl rfl,exchange (j+1) i x⟩
      · exact ⟨_,.inr ⟨_,.inr ⟨v,a,rfl⟩,rfl⟩,.swap _ _ _⟩
    · intro z m
      simp only [two,one,List.mem_append,List.mem_cons,List.mem_map] at m ⊢
      rcases m with ⟨u,rfl|⟨v,a,rfl⟩,rfl⟩|⟨u,⟨v,a,rfl⟩|⟨v,a,rfl⟩,rfl⟩
      · exact ⟨_,.inl ⟨_,.inl rfl,rfl⟩,exchange j i x⟩
      · exact ⟨_,.inr ⟨_,.inl ⟨v,a,rfl⟩,rfl⟩,exchange j (i+1) v⟩
      · exact ⟨_,.inl ⟨_,.inr ⟨v,a,rfl⟩,rfl⟩,exchange (j+1) i v⟩
      · exact ⟨_,.inr ⟨_,.inr ⟨v,a,rfl⟩,rfl⟩,.swap _ _ _⟩
  | trans _ _ f g =>
    constructor
    · intro z h
      obtain ⟨v,l,t⟩ := f.1 _ h
      obtain ⟨u,n,b⟩ := g.1 _ l
      exact ⟨_,n,t.trans b⟩
    · intro z h
      obtain ⟨v,l,t⟩ := f.2 _ h
      obtain ⟨u,n,b⟩ := g.2 _ l
      exact ⟨_,n,t.trans b⟩

theorem size_perm {x y : Piles} (h : x.Perm y) : mass x=mass y ∧ peak x=peak y := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp only [mass,peak]; omega
  | swap => simp only [mass,peak]; omega
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1,ih1.2.trans ih2.2⟩

theorem perm {x y : Piles} (h : x.Perm y) (n : Nat) : D x n=D y n := by
  induction eq : mass x+n using Nat.strongRecOn generalizing x y n with
  | ind r ih =>
    have half : ∀ a b : Piles,a.Perm b → mass a+n=r → ∀ j, nim.opt a n j → nim.opt b n j := by
      intro a b p s j l
      rcases l with ⟨m,t,rfl⟩|⟨z,t,q⟩|⟨z,t,rfl⟩
      · exact .inl ⟨m,t,(ih _ (by omega) p m rfl).symm⟩
      · obtain ⟨u,g,f⟩ := (match_perm p).1 _ t
        have := one_less (show z∈one a from t)
        refine .inr (.inl ⟨u,g,?_⟩)
        rcases q with rfl|⟨m,k,rfl⟩
        · exact .inl (ih _ (by omega) f n rfl).symm
        · exact .inr ⟨m,k,(ih _ (by omega) f m rfl).symm⟩
      · obtain ⟨u,g,f⟩ := (match_perm p).2 _ t
        have := two_less (show z∈two a from t)
        exact .inr (.inr ⟨u,g,(ih _ (by omega) f n rfl).symm⟩)
    have e : nim.opt x n=nim.opt y n := by
      funext j; apply propext
      exact ⟨half _ _ h eq j,half _ _ h.symm (by rw [← (size_perm h).1]; exact eq) j⟩
    have v := nim.law x n
    rw [e] at v
    exact rule_eq v (nim.law y n)

theorem largest {x : Piles} (p : 0<peak x) :
    ∃ w,x.Perm (pile (peak x) w) ∧ mass x=peak x+mass w := by
  induction x with
  | nil => simp [peak] at p
  | cons i x ih =>
    simp only [peak,mass]
    by_cases g : peak x ≤ i+1
    · rw [Nat.max_eq_left g]; exact ⟨x,.refl _,rfl⟩
    obtain ⟨w,h,k⟩ := ih (by omega)
    rw [Nat.max_eq_right (by omega : i+1≤peak x)]
    exact ⟨i::w,(List.Perm.cons i h).trans (exchange (i+1) (peak x) w),by simp only [mass];omega⟩

end Pass.Nim
