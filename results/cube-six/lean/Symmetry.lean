import Hidden

/-! Six bit complements and five adjacent coordinate exchanges generate
the symmetries used in the certificate. Only their validity is needed.
The list supplied by the search can be any composition of these maps. -/
namespace CubeSix

structure Shift where
  d : Nat
  lo : Board
  hi : Board

def spec (g : Fin 11) : Shift :=
  match g.val with
  | 0 => ⟨1, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa⟩
  | 1 => ⟨2, 0x3333333333333333, 0xcccccccccccccccc⟩
  | 2 => ⟨4, 0x0f0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0⟩
  | 3 => ⟨8, 0x00ff00ff00ff00ff, 0xff00ff00ff00ff00⟩
  | 4 => ⟨16, 0x0000ffff0000ffff, 0xffff0000ffff0000⟩
  | 5 => ⟨32, 0x00000000ffffffff, 0xffffffff00000000⟩
  | 6 => ⟨1, 0x2222222222222222, 0x4444444444444444⟩
  | 7 => ⟨2, 0x0c0c0c0c0c0c0c0c, 0x3030303030303030⟩
  | 8 => ⟨4, 0x00f000f000f000f0, 0x0f000f000f000f00⟩
  | 9 => ⟨8, 0x0000ff000000ff00, 0x00ff000000ff0000⟩
  | _ => ⟨16, 0x00000000ffff0000, 0x0000ffff00000000⟩

def atIndex (g : Fin 11) (i : Square) : Square :=
  let a := spec g
  let v := if a.hi.getLsbD i.val then i.val - a.d
           else if a.lo.getLsbD i.val then a.d + i.val else i.val
  ⟨v % 64, Nat.mod_lt _ (by decide)⟩

def change (g : Fin 11) (s : Board) : Board :=
  let a := spec g
  flip a.d a.lo a.hi s ||| (s &&& ~~~(a.lo ||| a.hi))

private theorem checked : ∀ g : Fin 11, ∀ i : Square,
    let a := spec g
    let v := (atIndex g i).val
    (a.hi.getLsbD i.val = true ∧ a.lo.getLsbD i.val = false ∧
      a.d ≤ i.val ∧ i.val - a.d = v) ∨
    (a.hi.getLsbD i.val = false ∧ a.lo.getLsbD i.val = true ∧
      a.d + i.val = v) ∨
    (a.hi.getLsbD i.val = false ∧ a.lo.getLsbD i.val = false ∧ i.val = v) := by
  decide +kernel

theorem twice : ∀ g : Fin 11, ∀ i, atIndex g (atIndex g i) = i := by decide +kernel

instance (i j : Square) : Decidable (neighbours i j) := by
  unfold neighbours
  dsimp
  infer_instance

set_option maxHeartbeats 4000000 in
theorem edge : ∀ g : Fin 11, ∀ i j, neighbours i j → neighbours (atIndex g i) (atIndex g j) := by
  decide +kernel

@[simp] theorem has_change (g : Fin 11) (s : Board) (i : Square) :
    has (change g s) i ↔ has s (atIndex g i) := by
  simp only [change,has,flip,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  rcases checked g i with ⟨hh,hl,hd,he⟩|⟨hh,hl,he⟩|⟨hh,hl,he⟩
  · rw [hh,hl]
    simp [show ¬i.val < (spec g).d by omega,i.isLt,he]
  · rw [hh,hl]
    simp [i.isLt,he]
  · rw [hh,hl]
    simp only [Bool.and_false,Bool.false_or,he]
    <;> simp

@[simp] theorem change_twice (g : (Fin 11)) (s : Board) : change g (change g s) = s := by
  apply extBoard
  intro i
  simp [twice g]

theorem change_legal (g : (Fin 11)) {s t : Board} (h : legal s t) :
    legal (change g s) (change g t) := by
  rw [legal_sub] at h ⊢
  refine ⟨fun e => h.1 (by simpa using congrArg (change g) e),?_,?_⟩
  · intro i hi
    exact (has_change g t i).mpr (h.2.1 _ ((has_change g s i).mp hi))
  intro i hi
  rw [has_or,has_change,has_near]
  rcases (has_or _ _ _).mp (h.2.2 _ ((has_change g t i).mp hi)) with hs|hn
  · exact .inl hs
  obtain ⟨j,hj,he⟩ := (has_near _ _).mp hn
  exact .inr ⟨atIndex g j,by simpa [twice g] using hj,by simpa [twice g] using edge g _ _ he⟩

theorem same_outcome (g : (Fin 11)) (s : Board) : Wins (change g s) ↔ Wins s := by
  induction s using Wins.induct with
  | case1 s ih =>
    rw [wins_iff, wins_iff s]
    constructor
    · rintro ⟨t,ht,hn⟩
      have ha := change_legal g ht
      rw [change_twice] at ha
      refine ⟨change g t,ha,fun he => hn ?_⟩
      have := (ih _ ((legal_iff _ _).mpr ha)).mpr he
      rwa [change_twice] at this
    · rintro ⟨t,ht,hn⟩
      exact ⟨change g t,change_legal g ht,fun he => hn ((ih t ((legal_iff _ _).mpr ht)).mp he)⟩


theorem change_near (g : Fin 11) (s : Board) : near (change g s) = change g (near s) := by
  apply extBoard
  intro i
  rw [has_near,has_change,has_near]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨_,(has_change _ _ _).mp hj,edge _ _ _ he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨atIndex g j,by simpa [twice] using hj,by simpa [twice] using edge g _ _ he⟩

theorem change_cold {w : Board} (g : Fin 11) (h : Cold w) : Cold (change g w) := by
  intro s hw hc hs
  apply h (change g s) _ _ ((same_outcome g s).mpr hs)
  · rw [← change_twice g w,← hw]
    apply extBoard
    intro i
    simp only [white,change_near,has_change,has_not,has_or]
  · have e : spare (change g s) = change g (spare s) := by
      have c : white (change g s) = change g (white s) := by
        apply extBoard
        intro i
        simp only [white,change_near,has_change,has_not,has_or]
      apply extBoard
      intro i
      simp only [spare,c,boundary,change_near,has_change,has_and,has_not]
    rw [e,hc]
    apply extBoard
    intro i
    simp only [has_change,has_zero]

def transport : List Nat → Board → Board
  | [], w => w
  | a::xs, w => transport xs (change ⟨a % 11,Nat.mod_lt _ (by decide)⟩ w)

theorem carry (xs : List Nat) (w : Board) (h : Cold w) : Cold (transport xs w) := by
  induction xs generalizing w with
  | nil => exact h
  | cons _ _ ih => exact ih _ (change_cold _ h)

theorem transport_win (xs : List Nat) (s : Board) : Wins (transport xs s) ↔ Wins s := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => rw [transport,ih,same_outcome]

def originTo (i : Square) := (List.range 6).filter fun d => i.val.testBit d
theorem all_origins : ∀ i : Square, transport (originTo i) (single 0) = single i := by
  decide +kernel

theorem every_opening (h : ¬Wins (single 0)) : Goal := by
  intro i hi
  rw [← all_origins i,transport_win] at hi
  exact h hi

end CubeSix
