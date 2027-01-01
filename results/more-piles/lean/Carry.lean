import Scores

namespace Caps
set_option maxHeartbeats 1400000

theorem unchanged (x : Board) (n : Nat) (l : 1≤n) :
    O ((n+2)::x)=O (n::x) ∧ E ((n+2)::x)=E (n::x) ∧
    (2≤n → U ((n+2)::x)=U (n::x)) ∧ (n=1 → 0<U ((n+2)::x)) := by
  have := cons n x;have := cons (n+2) x;omega

theorem cold_stays {k n : Nat} (x : Board) (l : 2≤n) :
    Cold k ((n+2)::x) ↔ Cold k (n::x) := by
  obtain ⟨a,b,c,_⟩ := unchanged x n (by omega)
  simp only [Cold,B,C,F,a,b,c l]

theorem raise_score {k n t : Nat} {x : Board} (l : 1≤n)
    (g : Score k (n::x) t) (w : 2≤n ∨ ¬C k (n::x)) :
    Score k ((n+2)::x) (t+2) := by
  obtain ⟨a,b,c,_⟩ := unchanged x n l
  simp only [Score,B,C,F,List.sum_cons,a,b] at g w ⊢
  rcases g with ⟨p,q|q|q⟩|⟨p,q⟩|⟨p,q|q⟩
  · exact .inl ⟨p,.inl ⟨q.1,by omega⟩⟩
  · exact .inl ⟨p,.inr (.inl ⟨q.1,by omega⟩)⟩
  · exact .inl ⟨p,.inr (.inr ⟨q.1,by omega⟩)⟩
  · exact .inr (.inl ⟨p,by omega⟩)
  · exact .inr (.inr ⟨by omega,.inl ⟨q.1,by omega⟩⟩)
  · exact .inr (.inr ⟨by omega,.inr ⟨q.1,by omega⟩⟩)

theorem lower_score {k n t : Nat} {x : Board} (l : 1≤n)
    (g : Score k ((n+2)::x) t) :
    Score k (n::x) (t-2) ∧ 2≤t := by
  obtain ⟨a,b,c,d⟩ := unchanged x n l
  have := caps (n::x)
  simp only [Score,B,C,F,H,W,List.sum_cons,a,b] at g this ⊢
  rcases g with ⟨p,q|q|q⟩|⟨p,q⟩|⟨p,q|q⟩
  · exact ⟨.inl ⟨p,.inl ⟨q.1,by omega⟩⟩,by omega⟩
  · exact ⟨.inl ⟨p,.inr (.inl ⟨q.1,by omega⟩)⟩,by omega⟩
  · exact ⟨.inl ⟨p,.inr (.inr ⟨q.1,by omega⟩)⟩,by omega⟩
  · exact ⟨.inr (.inl ⟨p,by omega⟩),by omega⟩
  · exact ⟨.inr (.inr ⟨by omega,.inl ⟨q.1,by omega⟩⟩),by omega⟩
  · exact ⟨.inr (.inr ⟨by omega,.inr ⟨q.1,by omega⟩⟩),by omega⟩

theorem no_faster {k n : Nat} (hk : 2≤k) (x : Board) (l : 2≤n)
    (h : Zone k (n::x)) (u : Zone k ((n+2)::x)) (f : ¬Cold k (n::x)) :
    L k (n::x)+2≤L k ((n+2)::x) := by
  obtain ⟨y,⟨j,m,b,c⟩,s,w⟩ := win_child hk _ u (fun z => f ((cold_stays x l).mp z))
  cases m with
  | @skip _ y _ _ q =>
    obtain ⟨p,v⟩ := lower_score (by omega : 1≤n) s
    have := upper_move hk h ⟨j,.skip n q,b,c⟩ p
    omega
  | @hit _ y t _ q =>
    obtain ⟨i,rfl⟩ : ∃ i,n=i+1 := ⟨n-1,by omega⟩
    obtain ⟨p,v⟩ := lower_score (by omega : 1≤i) s
    have := upper_move hk h ⟨t+1,.hit i q,b,c⟩ p
    omega

theorem small_zone {k : Nat} (hk : 5≤k) (x : Board) (n : Nat) (l : x.sum≤2*k+2) : Zone k (n::x) := by
  have := clipped n x;have := caps x
  unfold H at *
  exact enter hk (by omega) (by unfold H;omega)

end Caps
