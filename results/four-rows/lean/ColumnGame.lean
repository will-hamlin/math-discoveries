import Interval

/-! A strict growth of the occupied word is exactly one LinkStones move.
A language satisfying the two local winner conditions is consequently
the losing set of the game on every board in our domain. -/
namespace Strip.Scan

def position (xs : List Nat) := vacancies xs.length (pack xs)

theorem to_move {xs ys : List Nat} (a : Fits xs) (g : Grow 0 xs ys) (h : xs ≠ ys) :
    ∃ m, legal (position xs) m ∧ play (position xs) m = position ys := by
  let m := pack ys ∖ₘ pack xs
  obtain ⟨st,ts⟩ := (grow_iff (by decide) a g.fits g.length).mp g
  have nz : m ≠ 0 := by
    intro e
    have back : sub (pack ys) (pack xs) := diff_zero.mp e
    exact h (same_pack a g.fits g.length (Nat.le_antisymm st.le back.le))
  have subm : sub m (position xs).b := by
    apply subset.mpr
    intro i hi
    obtain ⟨b,c⟩ := (hdiff _ _ _).mp hi
    have board := subset.mp (packed g.fits) _ b
    rw [← g.length] at board
    have u := subset.mp ts _ b
    simp only [room,hor,hzero] at u
    exact (hand _ _ _).mpr ⟨(hdiff _ _ _).mpr ⟨board,c⟩,(u.resolve_right id).resolve_left c⟩
  have e : pack xs ||| m = pack ys := by
    apply Strip.ext
    intro i
    have s := subset.mp st i
    simp only [hor,m,hdiff]
    grind
  refine ⟨m,⟨nz,subm⟩,?_⟩
  unfold position at *
  rw [advance_board subm,e,g.length]

theorem from_move {xs : List Nat} (a : Fits xs) {m : Nat} (h : legal (position xs) m) :
    ∃ ys, Grow 0 xs ys ∧ xs ≠ ys ∧ play (position xs) m = position ys := by
  have good (i : Nat) (hi : has m i) :
      (has (strip xs.length) i ∧ ¬has (pack xs) i) ∧ has (near (pack xs)) i := by
    simpa only [position,vacancies,hand,hdiff] using subset.mp h.2 i hi
  have s := union_sub (packed a) (subset.mpr (fun i hi => (good i hi).1.1))
  obtain ⟨ys,b,n,e⟩ := unpack s
  refine ⟨ys,(grow_iff (by decide) a b n.symm).mpr ?_,?_,?_⟩
  · rw [e]
    refine ⟨incl_left _ _,subset.mpr ?_⟩
    intro i hi
    rcases (hor _ _ _).mp hi with g|g
    · exact (hor _ _ _).mpr (Or.inl ((hor _ _ _).mpr (Or.inl g)))
    · exact (hor _ _ _).mpr (Or.inl ((hor _ _ _).mpr (Or.inr (good i g).2)))
  · intro same
    obtain ⟨i,hi⟩ := witness h.1
    rw [← same] at e
    exact (good i hi).1.2 (e.symm ▸ (show has (pack xs ||| m) i from (hor _ _ _).mpr (.inr hi)))
  · have subm : sub m (vacancies xs.length (pack xs)).b := h.2
    unfold position
    rw [advance_board subm,n,e]

def Kernel (P : List Nat → Prop) : Prop :=
  ∀ xs, Along 16 xs → (P xs ↔ ¬ ∃ ys, Grow 0 xs ys ∧ xs ≠ ys ∧ P ys)

theorem Kernel.correct {P : List Nat → Prop} (k : Kernel P) {xs : List Nat}
    (a : Along 16 xs) : ¬Wins (position xs) ↔ P xs := by
  induction eq : (position xs).size using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    have v : (position xs).Valid := vacancies_valid _ _
    have step {ys : List Nat} (g : Grow 0 xs ys) {m : Nat}
        (h : legal (position xs) m) (e : play (position xs) m = position ys) :
        ¬Wins (play (position xs) m) ↔ P ys := by
      have lt := smaller v h
      rw [eq,e] at lt
      rw [e]
      exact ih _ lt (a.grow g) rfl
    rw [k xs a,wins v]
    apply not_congr
    constructor
    · rintro ⟨m,h,u⟩
      obtain ⟨ys,g,d,e⟩ := from_move a.fits h
      exact ⟨ys,g,d,(step g h e).mp u⟩
    · rintro ⟨ys,g,d,u⟩
      obtain ⟨m,h,e⟩ := to_move a.fits g d
      exact ⟨m,h,(step g h e).mpr u⟩

end Strip.Scan
