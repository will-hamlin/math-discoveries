import Carry

namespace Caps
set_option maxHeartbeats 1300000

theorem tiny {x : Board} (h : high x≤2) : U x=0 ∧ V x=0 := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons n x ih =>
    simp only [high] at h
    have := ih (by omega)
    have := cons n x
    omega

theorem exchange {k j t : Nat} (hk : 2≤k) {x y : Board} (h : high x≤2)
    (q : Take x y j) (u : j+1≤k) (m : C k (1::y)) (s : Score k (1::y) t) :
    ∃ z,move k (4::x) z ∧ Score k z (t+2) := by
  obtain ⟨a,b,c,d,hc,f,r⟩ := q.summary
  have sz := q.sum
  have sm := tiny h
  have sy := tiny (show high y≤2 by omega)
  have one : O (1::y)=O y+1 ∧ E (1::y)=E y ∧ U (1::y)=U y := ⟨rfl,rfl,rfl⟩
  simp only [Score,B,C,F,List.sum_cons,one.1,one.2.1,one.2.2] at s m
  simp only [Can,Net] at hc r
  by_cases z : E y=0
  · obtain ⟨w,⟨i,l,p,v⟩,nw,e⟩ := build (k:=k) x (a+1) b 0 0
      (by unfold Can;omega) (by omega) (by omega)
    refine ⟨4::w,⟨i,.skip _ l,p,v⟩,.inr (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)⟩
    · change k<O w ∧ O w+2*(E w+1)=2*k+2 ∧ U w=0
      unfold Net at nw;omega
    · change 0<E w+1;omega
    · change t+2+O w=4+w.sum+2
      unfold Net at nw;omega
  · obtain ⟨w,⟨i,l,p,v⟩,nw,e⟩ := build (k:=k) x a (b+1) 0 0
      (by unfold Can;omega) (by omega) (by omega)
    refine ⟨4::w,⟨i,.skip _ l,p,v⟩,.inr (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)⟩
    · change k<O w ∧ O w+2*(E w+1)=2*k+2 ∧ U w=0
      unfold Net at nw;omega
    · change 0<E w+1;omega
    · change t+2+O w=4+w.sum+2
      unfold Net at nw;omega

theorem local_period {k n : Nat} (hk : 2≤k) (x : Board) (l : 2≤n)
    (h : Zone k (n::x)) (u : Zone k ((n+2)::x))
    (e : n=2 → high x≤2) : L k ((n+2)::x)=L k (n::x)+2 := by
  by_cases f : Cold k (n::x)
  · have a := raise_score (by omega : 1≤n) (scored hk _ h f) (.inl l)
    exact (identified hk u a).1
  have low := no_faster hk x l h u f
  have up : L k ((n+2)::x)≤L k (n::x)+2 := by
    obtain ⟨y,⟨j,m,b,c⟩,s,w⟩ := win_child hk _ h f
    cases m with
    | @skip _ y _ _ q =>
      have a := raise_score (by omega : 1≤n) s (.inl l)
      have := upper_move hk u ⟨j,.skip _ q,b,c⟩ a
      omega
    | @hit _ y t i q =>
      by_cases g : 2≤i ∨ ¬C k (i::y)
      · have a := raise_score (by omega : 1≤i) s g
        have := upper_move hk u ⟨t+1,.hit _ q,b,c⟩ a
        omega
      · have a : i=1 := by omega
        subst i
        have z : C k (1::y) := by
          apply Classical.byContradiction; intro r;exact g (.inr r)
        obtain ⟨w',l',p⟩ := exchange hk (e rfl) q c z s
        have := upper_move hk u l' p
        omega
  omega

end Caps
