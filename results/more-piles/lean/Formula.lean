import Scores

/-! Three possible destinations for a winning move.  After the single
pass that counts the piles there are no recursive game calls. -/
namespace Caps
set_option maxHeartbeats 1900000

def valueA (k s e : Nat) :=
  if e≤k then s else if e=k+1 then s+2-2*k else s-2
def valueB (k s : Nat) := s+1-k
def valueC (k s e : Nat) := s+2*max e 1-2*k

abbrev reachA (k : Nat) (x : Board) := 1≤O x ∧ O x≤k
abbrev reachB (k : Nat) (x : Board) :=
  k+1≤support x ∧ E x+U x≤k+1 ∧ k+1<F x ∧ F x≤2*k+1

/-- In a move to C, all U large odd piles must be touched, and exactly
extra further piles must be chosen from the ones and twos. -/
def extra (k : Nat) (x : Board) := W x-(2*k+2)
def twos (k : Nat) (x : Board) := min (extra k x) (E x-V x)
def leftE (k : Nat) (x : Board) := E x+U x-twos k x
abbrev reachC (k : Nat) (x : Board) :=
  2*k+2≤W x ∧ 1≤extra k x+U x ∧ extra k x+U x≤k ∧
  extra k x+U x+V x≤O x+E x ∧ 2*leftE k x≤k+1

def tryA (k : Nat) (x : Board) :=
  if reachA k x then valueA k (x.sum-O x) (E x+U x)+1 else x.sum+1
def tryB (k : Nat) (x : Board) :=
  if reachB k x then valueB k (x.sum+k+1-F x)+1 else x.sum+1
def tryC (k : Nat) (x : Board) :=
  if reachC k x then valueC k (x.sum-(extra k x+U x)) (leftE k x)+1 else x.sum+1

def forecast (k : Nat) (x : Board) :=
  if O x=0 then valueA k x.sum (E x)
  else if O x=k+1 ∧ E x=0 then valueB k x.sum
  else if k<O x ∧ F x=2*k+2 ∧ U x=0 then valueC k x.sum (E x)
  else min (tryA k x) (min (tryB k x) (tryC k x))

theorem exactA {k : Nat} (hk : 2≤k) {x : Board} (h : Zone k x) (a : O x=0) :
    L k x=valueA k x.sum (E x) := by
  have q := scored hk x h (.inl a)
  simp only [Score,B,C] at q
  unfold valueA;split <;> first | omega | split <;> omega

theorem exactB {k : Nat} (hk : 2≤k) {x : Board} (h : Zone k x) (b : B k x) :
    L k x=valueB k x.sum := by
  have q := scored hk x h (.inr (.inl b))
  simp only [Score,B,C,F] at q b
  unfold valueB;omega

theorem exactC {k : Nat} (hk : 2≤k) {x : Board} (h : Zone k x) (c : C k x) :
    L k x=valueC k x.sum (E x) := by
  have q := scored hk x h (.inr (.inr c))
  simp only [Score,B,C,F] at q c
  unfold valueC;omega

theorem greedy {k : Nat} {x : Board} (r : reachC k x) :
    ∃ y,move k x y ∧ C k y ∧ E y=leftE k x ∧ y.sum+(extra k x+U x)=x.sum := by
  have v := caps x
  have l : twos k x≤extra k x := Nat.min_le_left _ _
  obtain ⟨y,m,g,s⟩ := build (k:=k) x (extra k x-twos k x) (twos k x) (U x) 0
    (by simp only [Can,reachC,twos] at *;omega)
    (by unfold reachC at r;omega) (by unfold reachC at r;omega)
  refine ⟨y,m,?_,?_,by omega⟩
  · simp only [C,F,Net,reachC,leftE,extra,W] at *
    omega
  · unfold leftE;unfold Net at g;omega

theorem mustC {k : Nat} {x y : Board} (m : move k x y) (c : C k y) :
    reachC k x ∧ leftE k x≤E y ∧ y.sum+(extra k x+U x)=x.sum := by
  obtain ⟨a,b,u,v,f,n,l,r,t⟩ := desc m
  have h := caps x
  simp only [C,F,Can,Net] at f n c
  have p : extra k x=a+b := by unfold extra W F;omega
  have q : b≤twos k x := by unfold twos;omega
  have d : leftE k x≤E y := by unfold leftE;omega
  refine ⟨?_,d,by omega⟩
  unfold reachC W F;omega

theorem limit (k : Nat) (x : Board) : L k x≤x.sum :=
  Nat.le_of_lt_succ (Seven.Clock.game (move k) List.sum (down k) x).isLt

theorem estimates {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) :
    L k x≤tryA k x ∧ L k x≤tryB k x ∧ L k x≤tryC k x := by
  have z := limit k x
  refine ⟨?_,?_,?_⟩
  · unfold tryA;split
    next r =>
      obtain ⟨y,m,g,s,t⟩ := to_even x r.1 r.2
      have u := zone_child h m
      have e := upper_move hk h m (scored hk y u (.inl g))
      rw [exactA hk u g,s,show y.sum=x.sum-O x by omega] at e
      exact e
    · omega
  · unfold tryB;split
    next r =>
      obtain ⟨y,m,g,t⟩ := to_B x r.1 r.2.1 r.2.2.1 r.2.2.2
      have u := zone_child h m
      have e := upper_move hk h m (scored hk y u (.inr (.inl g)))
      rw [exactB hk u g,show y.sum=x.sum+k+1-F x by omega] at e
      exact e
    · omega
  · unfold tryC;split
    next r =>
      obtain ⟨y,m,g,s,t⟩ := greedy r
      have u := zone_child h m
      have e := upper_move hk h m (scored hk y u (.inr (.inr g)))
      rw [exactC hk u g,s,show y.sum=x.sum-(extra k x+U x) by omega] at e
      exact e
    · omega

theorem fastest {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) (n : ¬Cold k x) :
    L k x=min (tryA k x) (min (tryB k x) (tryC k x)) := by
  have est := estimates hk x h
  obtain ⟨y,m,s,r⟩ := win_child hk x h n
  have u := zone_child h m
  obtain ⟨a,b,c,d,p,q,l,t,v⟩ := desc m
  simp only [Can,Net] at p q
  rcases score_cold s with g|g|g
  · have f : reachA k x ∧ E y=E x+U x ∧ y.sum=x.sum-O x := by
      unfold reachA;omega
    have e : tryA k x=L k x := by
      rw [tryA,if_pos f.1,← f.2.2,← f.2.1,← exactA hk u g,r]
    omega
  · have f : reachB k x ∧ y.sum=x.sum+k+1-F x := by
      unfold B at g
      unfold reachB support F;omega
    have e : tryB k x=L k x := by
      rw [tryB,if_pos f.1,← f.2,← exactB hk u g,r]
    omega
  · obtain ⟨j,i,w⟩ := mustC m g
    have e : tryC k x≤L k x := by
      rw [tryC,if_pos j,r,exactC hk u g,show x.sum-(extra k x+U x)=y.sum by omega]
      unfold valueC;omega
    omega

theorem formula {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) :
    L k x=forecast k x := by
  unfold forecast
  split
  next a => exact exactA hk h a
  next a =>
    split
    next b => exact exactB hk h b
    next b =>
      split
      next c => exact exactC hk h c
      next c => exact fastest hk x h (by simp only [Cold,B,C];omega)

end Caps
