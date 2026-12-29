import Game

/-! Compute all neighbors together. Each term toggles one coordinate.
The rest of the file adapts the spare-vertex argument from the 8 by 8 proof. -/
namespace CubeSix

def flip (d : Nat) (lo hi x : Board) : Board :=
  ((x <<< d) &&& hi) ||| ((x >>> d) &&& lo)

def near (s : Board) : Board :=
  flip 1 0x5555555555555555 0xaaaaaaaaaaaaaaaa s |||
  flip 2 0x3333333333333333 0xcccccccccccccccc s |||
  flip 4 0x0f0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0 s |||
  flip 8 0x00ff00ff00ff00ff 0xff00ff00ff00ff00 s |||
  flip 16 0x0000ffff0000ffff 0xffff0000ffff0000 s |||
  flip 32 0x00000000ffffffff 0xffffffff00000000 s

abbrev Good (d : Nat) (lo hi : Board) : Prop :=
  ∀ i : Square,
    (hi.getLsbD i.val = true ∧ lo.getLsbD i.val = false ∧
      d ≤ i.val ∧ i.val - d = (i.val ^^^ d)) ∨
    (hi.getLsbD i.val = false ∧ lo.getLsbD i.val = true ∧
      d + i.val < 64 ∧ d + i.val = (i.val ^^^ d))

theorem good1 : Good 1 0x5555555555555555 0xaaaaaaaaaaaaaaaa := by decide +kernel
theorem good2 : Good 2 0x3333333333333333 0xcccccccccccccccc := by decide +kernel
theorem good4 : Good 4 0x0f0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0 := by decide +kernel
theorem good8 : Good 8 0x00ff00ff00ff00ff 0xff00ff00ff00ff00 := by decide +kernel
theorem good16 : Good 16 0x0000ffff0000ffff 0xffff0000ffff0000 := by decide +kernel
theorem good32 : Good 32 0x00000000ffffffff 0xffffffff00000000 := by decide +kernel

theorem flip_at {d : Nat} {lo hi : Board} (g : Good d lo hi) (s : Board) (i : Square) :
    (flip d lo hi s).getLsbD i.val = s.getLsbD (i.val ^^^ d) := by
  simp only [flip,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  rcases g i with ⟨hh,hl,hd,he⟩ | ⟨hh,hl,hd,he⟩
  · rw [hh,hl]
    simp [show ¬i.val < d by omega,i.isLt,he]
  · rw [hh,hl]
    simp [he]

theorem near_iff (s : Board) (i : Square) :
    (near s).getLsbD i.val = true ↔
    ∃ j : Square, s.getLsbD j.val = true ∧ neighbours i j := by
  have e (d : Nat) : s.getLsbD (i.val ^^^ d) = true ↔
      ∃ j : Square, s.getLsbD j.val = true ∧ i.val ^^^ j.val = d := by
    constructor
    · intro h
      exact ⟨⟨_,BitVec.lt_of_getLsbD h⟩,h,by simp [← Nat.xor_assoc]⟩
    · rintro ⟨j,h,rfl⟩
      simpa [← Nat.xor_assoc] using h
  simp only [near,BitVec.getLsbD_or,Bool.or_eq_true,
    flip_at good1,flip_at good2,flip_at good4,flip_at good8,flip_at good16,flip_at good32,e,neighbours]
  grind

def legal (s t : Board) : Prop :=
  s ≠ t ∧ s &&& t = s ∧ t &&& (s ||| near s) = t

theorem legal_iff (s t : Board) : Move s t ↔ legal s t := by
  unfold Move legal
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases h₁ : t.getLsbD k <;> cases h₂ : s.getLsbD k <;> simp
    exact (near_iff s ⟨k, hk⟩).2 (h ⟨k, hk⟩ h₁ h₂)
  · intro h i ht hs
    apply (near_iff s i).1
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_or, ht, hs, Bool.true_and,
      Bool.false_or] using h i.val i.isLt

theorem wins_iff (s : Board) : Wins s ↔ ∃ t : Board, legal s t ∧ ¬Wins t := by
  rw [Wins.eq_1]
  simp only [legal_iff, exists_prop]

def boundary (s : Board) : Board := near s &&& ~~~s
def white (s : Board) : Board := ~~~(s ||| near s)
def spare (s : Board) : Board := boundary s &&& ~~~(near (white s))

def has (s : Board) (i : Square) : Prop := s.getLsbD i.val = true

theorem extBoard {s t : Board} (h : ∀ i, has s i ↔ has t i) : s = t :=
  BitVec.eq_of_getLsbD_eq fun k hk => Bool.eq_iff_iff.mpr (h ⟨k, hk⟩)

theorem eqBoard {s t : Board} : s = t ↔ ∀ i, has s i ↔ has t i :=
  ⟨by rintro rfl i; rfl, extBoard⟩

@[simp] theorem has_or (s t : Board) (i : Square) :
    has (s ||| t) i ↔ has s i ∨ has t i := by simp [has]
@[simp] theorem has_and (s t : Board) (i : Square) :
    has (s &&& t) i ↔ has s i ∧ has t i := by simp [has]
@[simp] theorem has_not (s : Board) (i : Square) :
    has (~~~s) i ↔ ¬has s i := by simp [has, i.isLt]
@[simp] theorem has_zero (i : Square) : ¬has 0 i := by simp [has]
theorem has_near (s : Board) (i : Square) :
    has (near s) i ↔ ∃ j : Square, has s j ∧ neighbours i j := near_iff s i

theorem edge_sym {i j : Square} (h : neighbours i j) : neighbours j i := by
  simpa only [neighbours,Nat.xor_comm j.val i.val] using h

theorem cross {s : Board} {i j : Square} (h : has s i) (e : neighbours i j) :
    has (near s) j :=
  (has_near _ _).mpr ⟨i,h,edge_sym e⟩

def sub (x y : Board) : Prop := ∀ i, has x i → has y i

theorem sub_iff (x y : Board) : sub x y ↔ x &&& y = x := by
  simp only [sub, eqBoard, has_and]; grind

theorem legal_sub (s t : Board) :
    legal s t ↔ s ≠ t ∧ sub s t ∧ sub t (s ||| near s) := by
  simp only [sub_iff, legal]

theorem near_mono {x y : Board} (h : sub x y) : sub (near x) (near y) := by
  intro i hi
  obtain ⟨j,hj,he⟩ := (has_near _ _).mp hi
  exact (has_near _ _).mpr ⟨j,h j hj,he⟩

/-- The player may take the spare cells alone, or include them in a winning move
    in the position with all of them filled. -/
theorem win_spare (s : Board) (h : spare s ≠ 0) : Wins s := by
  let t := s ||| spare s
  have a : legal s t := by
    rw [legal_sub]
    simp only [ne_eq, eqBoard, sub, t, spare, boundary, has_or, has_and, has_not,
      has_zero] at h ⊢
    grind
  have b : sub (t ||| near t) (s ||| near s) := by
    intro i hi
    by_cases hx : has (s ||| near s) i
    · exact hx
    have hw : has (white s) i := (has_not _ _).mpr hx
    have ht : ¬has t i := fun y => hx (((legal_sub _ _).mp a).2.2 i y)
    obtain ⟨j,hj,he⟩ := (has_near _ _).mp (((has_or _ _ _).mp hi).resolve_left ht)
    have hn := cross hw he
    rcases (has_or _ _ _).mp hj with hj|hj
    · exact (has_or _ _ _).mpr (.inr ((has_near _ _).mpr ⟨j,hj,he⟩))
    · have hh := ((has_and _ _ _).mp hj).2
      exact ((has_not _ _).mp hh hn).elim
  rw [wins_iff]
  by_cases ht : Wins t
  · obtain ⟨u, hu, hl⟩ := (wins_iff t).1 ht
    refine ⟨u, ?_, hl⟩
    rw [legal_sub] at a hu ⊢
    unfold sub at a b hu ⊢
    rw [ne_eq, eqBoard] at a ⊢
    grind
  · exact ⟨t, a, ht⟩


end CubeSix
