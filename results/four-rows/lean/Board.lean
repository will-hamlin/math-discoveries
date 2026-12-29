import Play

/-! Relate the two masks used in the proof to the rule on occupied cells.
Only side-neighbors count. There is no edge across a column gap, and a
turn cannot use a stone which it places itself as a new point of contact. -/
namespace Strip

def touches (x r y s : Nat) : Prop :=
  (x = y ∧ (r+1 = s ∨ s+1 = r)) ∨ (r = s ∧ (x+1 = y ∨ y+1 = x))

theorem board_iff (n j : Nat) :
    has (strip n) j ↔ ∃ x < n, ∃ r < 4, j = 5*x+r := by
  induction n generalizing j with
  | zero => simp [strip]
  | succ n ih =>
    have four : has 15 j ↔ j < 4 := by
      by_cases h : j < 4
      · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
          unfold has <;> decide
      · have p : 15 < 2^j := Nat.lt_of_lt_of_le (by decide : 15 < 2^4)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [has,Nat.testBit_lt_two_pow p,h]
    have sh : has (strip n <<< 5) j ↔ 5 ≤ j ∧ has (strip n) (j-5) := by
      simp [has,Nat.testBit_shiftLeft]
    rw [strip,hor,four,sh,ih]
    constructor
    · rintro (h|⟨g,x,hx,r,hr,e⟩)
      · exact ⟨0,by omega,j,h,by omega⟩
      · exact ⟨x+1,by omega,r,hr,by omega⟩
    · rintro ⟨x,hx,r,hr,e⟩
      by_cases h : x = 0
      · exact .inl (by omega)
      · exact .inr ⟨by omega,x-1,by omega,r,hr,by omega⟩

theorem neighbor_iff {s n : Nat} (h : sub s (strip n)) {x r : Nat} (hr : r < 4) :
    has (near s) (5*x+r) ↔
      ∃ y < n, ∃ t < 4, has s (5*y+t) ∧ touches x r y t := by
  rw [near_iff]
  constructor
  · rintro ⟨j,hj,adj⟩
    obtain ⟨y,hy,t,ht,rfl⟩ := (board_iff n j).mp (subset.mp h j hj)
    exact ⟨y,hy,t,ht,hj,by unfold touches; omega⟩
  · rintro ⟨y,hy,t,ht,hj,adj⟩
    unfold touches at adj
    exact ⟨_,hj,by omega⟩

def vacancies (n s : Nat) : Pos :=
  ⟨(strip n ∖ₘ s) ∖ₘ near s, (strip n ∖ₘ s) &&& near s⟩

theorem vacancies_valid (n s : Nat) : (vacancies n s).Valid := by
  apply disjoint.mpr
  intro i
  simp only [vacancies,hand,hdiff]
  grind

theorem after_first (n x r : Nat) : vacancies n (site x r) = opening n x r := by
  have no : apart (site x r) (near (site x r)) := by
    apply disjoint.mpr
    intro j hj hit
    obtain ⟨k,hk,g⟩ := (near_iff _ _).mp hit
    simp only [site,has,Nat.testBit_two_pow,decide_eq_true_eq] at hj hk
    omega
  apply Pos.ext <;> apply ext <;> intro i <;>
    have sep := disjoint.mp no i <;>
    simp only [opening,vacancies,hand,hdiff,hor] <;> grind

theorem advance_board {n s m : Nat} (h : sub m (vacancies n s).b) :
    play (vacancies n s) m = vacancies n (s ||| m) := by
  apply Pos.ext <;> apply ext <;> intro i <;>
    have inc := subset.mp h i <;>
    simp only [play,advance,expose,vacancies,near_or,hand,hdiff,hor] at * <;> grind

def canTake (n s m : Nat) : Prop :=
  m ≠ 0 ∧ ∀ j, has m j → ∃ x < n, ∃ r < 4, j = 5*x+r ∧ ¬has s j ∧
    ∃ y < n, ∃ t < 4, has s (5*y+t) ∧ touches x r y t

theorem legal_iff {n s m : Nat} (h : sub s (strip n)) :
    legal (vacancies n s) m ↔ canTake n s m := by
  unfold legal canTake
  rw [subset]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hm j hj
    have q := hm j hj
    simp only [vacancies,hand,hdiff] at q
    obtain ⟨x,hx,r,hr,rfl⟩ := (board_iff _ _).mp q.1.1
    exact ⟨x,hx,r,hr,rfl,q.1.2,(neighbor_iff h hr).mp q.2⟩
  · intro hm j hj
    obtain ⟨x,hx,r,hr,rfl,a,b⟩ := hm j hj
    simp only [vacancies,hand,hdiff]
    exact ⟨⟨(board_iff _ _).mpr ⟨x,hx,r,hr,rfl⟩,a⟩,(neighbor_iff h hr).mpr b⟩

/-- From an occupied set s, the mover wins exactly when some nonempty
set of previously adjacent, vacant cells leaves a loss for the opponent. -/
theorem game_rule {n s : Nat} (h : sub s (strip n)) :
    Wins (vacancies n s) ↔ ∃ m, canTake n s m ∧ ¬Wins (vacancies n (s ||| m)) := by
  rw [wins (vacancies_valid n s)]
  constructor
  · rintro ⟨m,hm,lose⟩
    rw [advance_board hm.2] at lose
    exact ⟨m,(legal_iff h).mp hm,lose⟩
  · rintro ⟨m,hm,lose⟩
    have legalMove := (legal_iff h).mpr hm
    exact ⟨m,legalMove,by rwa [advance_board legalMove.2]⟩

end Strip
