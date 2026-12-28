import Common

namespace LinkStones

/-- Orthogonal neighbours, without subtracting occupied cells. -/
def near (s : Board) : Board :=
  ((s <<< 1) &&& (0xfefefefefefefefe : Board)) ||| ((s >>> 1) &&& (0x7f7f7f7f7f7f7f7f : Board))
  ||| (s <<< 8) ||| (s >>> 8)

private theorem fileMasks : ∀ i : Square,
    (0xfefefefefefefefe : Board).getLsbD i.val = decide (i.val % 8 ≠ 0) ∧
    (0x7f7f7f7f7f7f7f7f : Board).getLsbD i.val = decide (i.val % 8 ≠ 7) := by
  decide +kernel

theorem near_iff (s : Board) (i : Square) :
    (near s).getLsbD i.val = true ↔
    ∃ j : Square, s.getLsbD j.val = true ∧ neighbours i j := by
  simp only [near, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  rw [(fileMasks i).1, (fileMasks i).2]
  simp only [i.isLt, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro (((⟨⟨_, h⟩, _⟩ | ⟨h, _⟩) | ⟨_, h⟩) | h)
    all_goals exact ⟨⟨_, BitVec.lt_of_getLsbD h⟩, h, by unfold neighbours; dsimp; omega⟩
  · rintro ⟨j, hj, he⟩
    unfold neighbours at he
    dsimp at he
    rcases he with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · left; left; right
      rw [show 1 + i.val = j.val by omega]
      exact ⟨hj, by omega⟩
    · left; left; left
      rw [show i.val - 1 = j.val by omega]
      exact ⟨⟨by omega, hj⟩, by omega⟩
    · right; rwa [show 8 + i.val = j.val by omega]
    · left; right
      rw [show i.val - 8 = j.val by omega]
      exact ⟨by omega, hj⟩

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
  unfold neighbours at *
  dsimp at *
  grind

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

/- Work only with inaccessible cells (white) and legal next cells (boundary).
   A white cell with no white neighbour is a trap. Exposing it leaves a spare.
   We may hide all traps and the boundary cells that would expose them. -/
def traps (w : Board) : Board := w &&& ~~~near w
def trim (w b : Board) : Board × Board :=
  (w &&& near w, b &&& ~~~near (traps w))
def shape (s : Board) : Board × Board := trim (white s) (boundary s)

def remaining (w m : Board) : Board := w &&& ~~~near m
def front (w b m : Board) : Board := (b &&& ~~~m) ||| (w &&& near m)
def free (w b : Board) : Board := b &&& ~~~near w
def dropped (q : Board × Board) (m : Board) : Board :=
  free (remaining q.1 m) (front q.1 q.2 m)
def nextShape (q : Board × Board) (m : Board) : Board × Board :=
  trim (remaining q.1 m) (front q.1 q.2 m)

theorem near_join (s t : Board) : near (s ||| t) = near s ||| near t := by
  apply extBoard
  intro i
  simp only [has_or, has_near]
  grind

theorem raw_step (s m : Board) (h : sub m (boundary s)) :
    white (s ||| m) = remaining (white s) m ∧
    boundary (s ||| m) = front (white s) (boundary s) m := by
  apply And.intro <;> apply extBoard <;> intro i <;> specialize h i <;>
    simp only [remaining,front,white,boundary,near_join,has_and,has_not,has_or] at * <;> grind

theorem no_touch {x y : Board} (h : ∀ i, has x i → ¬has (near y) i) :
    ∀ j, has y j → ¬has (near x) j := by
  intro j hj h'
  obtain ⟨i,hi,e⟩ := (has_near _ _).mp h'
  exact h i hi (cross hj e)

theorem traps_protected (w : Board) : ∀ i, has w i → ¬has (near (traps w)) i := by
  apply no_touch
  simp only [traps, has_and, has_not]
  grind

theorem legal_add (s m : Board) (h : sub m (boundary s)) (hne : m ≠ 0) :
    legal s (s ||| m) := by
  simp only [legal_sub, ne_eq, eqBoard, sub, boundary, has_or, has_and, has_not, has_zero] at *
  grind

theorem legal_decompose {s t : Board} (h : legal s t) :
    ∃ m, m ≠ 0 ∧ sub m (boundary s) ∧ t = s ||| m := by
  refine ⟨t &&& ~~~s, ?_⟩
  simp only [legal_sub, ne_eq, eqBoard, sub, boundary, has_or, has_and, has_not, has_zero] at *
  grind

theorem no_trap_move {s m : Board} (h : sub m (boundary s))
    (clean : spare (s ||| m) = 0) : sub m (shape s).2 := by
  obtain ⟨hw,hb⟩ := raw_step s m h
  rw [spare,hb,hw] at clean
  intro i hi
  apply (has_and _ _ _).mpr
  refine ⟨h i hi, (has_not _ _).mpr ?_⟩
  intro reached
  obtain ⟨j,hj,e⟩ := (has_near _ _).mp reached
  have hm := cross hi e
  have hx : has (near (remaining (white s) m)) j := by
    have hx := (eqBoard.mp clean) j
    simp only [traps, front, has_and, has_not, has_or, has_zero] at hj hx
    grind
  exact (has_not _ _).mp ((has_and _ _ _).mp hj).2
    (near_mono (x := remaining (white s) m)
      (fun k hk => ((has_and _ _ _).mp hk).1) j hx)

theorem trim_sub {s m : Board} (h : sub m (shape s).2) : sub m (boundary s) :=
  fun i hi => ((has_and _ _ _).mp (h i hi)).1

/-- Previously hidden traps stay isolated. They protect exactly the same cells
    as before, so a later step can work on the smaller pair of masks. -/
theorem trim_step_aux (w b m : Board) (h : sub m (trim w b).2) :
    free (remaining w m) (front w b m) = dropped (trim w b) m ∧
    trim (remaining w m) (front w b m) = nextShape (trim w b) m := by
  let z := traps w
  let u := remaining (w &&& near w) m
  let v := front (w &&& near w) (b &&& ~~~near z) m
  let r := remaining w m
  let a := front w b m
  have hiz : ∀ i, has z i → ¬has (near m) i :=
    no_touch fun i hi => (has_not _ _).mp ((has_and _ _ _).mp (h i hi)).2
  have rwz : r = u ||| z := by
    apply extBoard
    intro i
    specialize hiz i
    simp only [r,u,z,remaining,traps,has_or,has_and,has_not] at hiz ⊢
    grind
  have av : v = a &&& ~~~near z := by
    apply extBoard
    intro i
    specialize hiz i
    have hh : has w i → ¬has (near z) i := traps_protected w i
    simp only [v,a,z,traps,front,has_and,has_or,has_not] at hiz hh ⊢
    grind
  have isolated : ∀ i, has z i → ¬has (near r) i := by
    intro i hi he
    exact (has_not _ _).mp ((has_and _ _ _).mp hi).2
      (near_mono (x := r) (fun k hk => ((has_and _ _ _).mp hk).1) i he)
  have sep : ∀ i, has u i → ¬has (near z) i :=
    fun i hi => traps_protected w i (((has_and _ _ _).mp (((has_and _ _ _).mp hi).1)).1)
  have eqTraps : traps r = traps u ||| z := by
    apply extBoard
    intro i
    specialize isolated i
    specialize sep i
    rw [rwz,near_join] at isolated
    rw [traps,rwz,near_join]
    simp only [traps,has_and,has_or,has_not] at isolated sep ⊢
    grind
  change free r a = free u v ∧ trim r a = trim u v
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · rw [free,free,av,rwz,near_join]
    apply extBoard
    simp only [has_and,has_or,has_not]
    grind
  · change r &&& near r = u &&& near u
    apply extBoard
    intro i
    specialize isolated i
    specialize sep i
    rw [rwz,near_join] at isolated ⊢
    simp only [has_and,has_or] at isolated ⊢
    grind
  · change a &&& ~~~near (traps r) = v &&& ~~~near (traps u)
    rw [av,eqTraps,near_join]
    apply extBoard
    simp only [has_and,has_or,has_not]
    grind

theorem trim_step {s m : Board} (h : sub m (shape s).2) :
    spare (s ||| m) = dropped (shape s) m ∧
    shape (s ||| m) = nextShape (shape s) m := by
  obtain ⟨hw,hb⟩ := raw_step s m (trim_sub h)
  change free (white (s ||| m)) (boundary (s ||| m)) = _ ∧
    trim (white (s ||| m)) (boundary (s ||| m)) = _
  rw [hw,hb]
  exact trim_step_aux _ _ _ h

abbrev Pattern := Board × Board

/-- A reply covers one opposing move that did not create a spare. -/
def Replies (P : Pattern → Prop) (q : Pattern) : Prop :=
  ∀ m : Board, m ≠ 0 → sub m q.2 → dropped q m = 0 →
    ∃ r : Board, r ≠ 0 ∧ sub r (nextShape q m).2 ∧
      dropped (nextShape q m) r = 0 ∧ P (nextShape (nextShape q m) r)

/-- A set closed under successful replies. Its soundness on the physical
    board follows by induction on the remaining game length. -/
def Ready (q : Pattern) : Prop :=
  ∃ P : Pattern → Prop, P q ∧ ∀ p, P p → Replies P p

theorem Replies.mono {q : Pattern} {P R : Pattern → Prop} (h : Replies P q)
    (inc : ∀ a, P a → R a) : Replies R q := by
  intro m hm hs hd
  obtain ⟨r,hr,hb,hf,hp⟩ := h m hm hs hd
  exact ⟨r,hr,hb,hf,inc _ hp⟩

theorem Ready.replies {q : Pattern} (h : Ready q) : Replies Ready q := by
  obtain ⟨P,hp,h⟩ := h
  exact (h _ hp).mono fun _ hx => ⟨P,hx,h⟩

theorem ready_of_replies (q : Pattern) (h : Replies Ready q) : Ready q := by
  refine ⟨fun p => p = q ∨ Ready p,.inl rfl,?_⟩
  intro p hp
  have a : Replies Ready p := hp.elim (fun e => e.symm ▸ h) Ready.replies
  exact a.mono fun _ hh => .inr hh

theorem Ready.losing {q : Pattern} (cert : Ready q) (s : Board) (_free_s : spare s = 0)
    (eqs : shape s = q) : ¬Wins s := by
  intro hw
  obtain ⟨t, ht, lose⟩ := (wins_iff s).mp hw
  obtain ⟨m, hm, hb, rfl⟩ := legal_decompose ht
  have hs : spare (s ||| m) = 0 := Classical.byContradiction fun hh => lose (win_spare _ hh)
  have hsub := no_trap_move hb hs
  obtain ⟨hd, hq⟩ := trim_step hsub
  rw [eqs] at hd hq hsub
  obtain ⟨r, hr, hrsub, hrfree, hrready⟩ := cert.replies m hm hsub (hd.symm.trans hs)
  rw [← hq] at hrsub hrfree hrready
  obtain ⟨h1,h2⟩ := trim_step hrsub
  have legal_reply := legal_add _ _ (trim_sub hrsub) hr
  exact lose ((wins_iff _).mpr
    ⟨_, legal_reply, hrready.losing _ (h1.trans hrfree) h2⟩)
termination_by 2^64 - s.toNat
decreasing_by
  have g₁ := grows ((legal_iff _ _).mpr ht)
  have g₂ := grows ((legal_iff _ _).mpr legal_reply)
  have := (s ||| m ||| r).isLt
  omega

theorem empty_boundary (u : Board) : Ready (u, 0) := by
  apply ready_of_replies
  intro m hm hb
  simp only [sub, has_zero] at hb
  exact (hm (extBoard fun i =>
    ⟨fun z => (hb i z).elim, fun z => (has_zero i z).elim⟩)).elim

end LinkStones
