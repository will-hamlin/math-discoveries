import Geometry

/-! Compress the game by keeping only the hidden vertices. A spare is a
playable vertex with no hidden neighbor. The preceding file proves that a
position with a spare wins. -/
namespace CubeSix

def border (w : Board) : Board := near w &&& ~~~w
def remaining (w m : Board) : Board := w &&& ~~~near m
def front (w b m : Board) : Board := (b &&& ~~~m) ||| (w &&& near m)
def dropped (w m : Board) : Board := front w (border w) m &&& ~~~near (remaining w m)
def Clean (w m : Board) : Prop := m ≠ 0 ∧ sub m (border w) ∧ dropped w m = 0

/-- Every physical board with this hidden set and no spare loses. -/
def Cold (w : Board) : Prop := ∀ s : Board, white s = w → spare s = 0 → ¬Wins s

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


theorem legal_add (s m : Board) (h : sub m (boundary s)) (hne : m ≠ 0) :
    legal s (s ||| m) := by
  simp only [legal_sub, ne_eq, eqBoard, sub, boundary, has_or, has_and, has_not, has_zero] at *
  grind

theorem legal_decompose {s t : Board} (h : legal s t) :
    ∃ m, m ≠ 0 ∧ sub m (boundary s) ∧ t = s ||| m := by
  refine ⟨t &&& ~~~s, ?_⟩
  simp only [legal_sub, ne_eq, eqBoard, sub, boundary, has_or, has_and, has_not, has_zero] at *
  grind


theorem border_eq {s : Board} (hc : spare s = 0) : boundary s = border (white s) := by
  apply extBoard
  intro i
  have h := eqBoard.mp hc i
  have e : ¬has s i ∨ ¬has (near (white s)) i := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,b⟩ := not_or.mp hn
    obtain ⟨j,hj,ij⟩ := (has_near _ _).mp (Classical.byContradiction b)
    exact (has_not _ _).mp hj ((has_or _ _ _).mpr (.inr (cross (Classical.byContradiction a) ij)))
  simp only [spare,border,boundary,white,has_and,has_not,has_or,has_zero] at h e ⊢
  grind

theorem play {s w m : Board} (hw : white s = w) (hc : spare s = 0)
    (hm : sub m (border w)) :
    white (s ||| m) = remaining w m ∧ spare (s ||| m) = dropped w m := by
  have eq := (border_eq hc).trans (congrArg border hw)
  obtain ⟨a,b⟩ := raw_step s m (eq.symm ▸ hm)
  rw [hw] at a b
  rw [eq] at b
  exact ⟨a,by rw [spare,a,b,dropped]⟩

theorem cold_of_replies {w : Board}
    (h : ∀ m, Clean w m → ∃ r, Clean (remaining w m) r ∧ Cold (remaining (remaining w m) r)) :
    Cold w := by
  intro s hw hc win
  obtain ⟨t,ht,hl⟩ := (wins_iff _).mp win
  obtain ⟨m,hm,hmb,rfl⟩ := legal_decompose ht
  rw [border_eq hc,hw] at hmb
  obtain ⟨a,b⟩ := play hw hc hmb
  have hs : spare (s ||| m) = 0 := Classical.byContradiction fun z => hl (win_spare _ z)
  obtain ⟨r,⟨hr,hrb,hrc⟩,cold⟩ := h m ⟨hm,hmb,b.symm.trans hs⟩
  obtain ⟨c,d⟩ := play a hs hrb
  rw [← a,← border_eq hs] at hrb
  exact hl ((wins_iff _).mpr ⟨_,legal_add _ _ hrb hr,cold _ c (d.trans hrc)⟩)

def traps (w : Board) : Board := w &&& ~~~near w
def active (w : Board) : Board := border w &&& ~~~near (traps w)

theorem active_sub {w m : Board} (h : Clean w m) : sub m (active w) := by
  intro i hi
  refine (has_and _ _ _).mpr ⟨h.2.1 i hi, (has_not _ _).mpr ?_⟩
  intro reach
  obtain ⟨j,hj,e⟩ := (has_near _ _).mp reach
  have hm := cross hi e
  have hh := eqBoard.mp h.2.2 j
  have hz : ¬has (near (remaining w m)) j := fun hz =>
    (has_not _ _).mp ((has_and _ _ _).mp hj).2
      (near_mono (x := remaining w m) (fun k hk => ((has_and _ _ _).mp hk).1) j hz)
  simp only [dropped,front,traps,has_and,has_or,has_not,has_zero] at hh hj
  grind

theorem independent_cold {w : Board} (h : w &&& near w = 0) : Cold w := by
  apply cold_of_replies
  intro m hm
  have am := active_sub hm
  have e : traps w = w := by
    apply extBoard
    intro i
    have hi := eqBoard.mp h i
    simp only [traps,has_and,has_not,has_zero] at hi ⊢
    grind
  apply (hm.1 _).elim
  apply extBoard
  intro i
  have hi := am i
  simp only [active,e,border,has_and,has_not,has_zero] at hi ⊢
  grind

/-- A clean move is determined by the vertices it exposes. -/
theorem recover {w m : Board} (h : Clean w m) :
    border w &&& ~~~near (remaining w m) = m := by
  have sep : ∀ i, has m i → ¬has (near (remaining w m)) i := by
    apply no_touch
    simp only [remaining,has_and,has_not]
    grind
  apply extBoard
  intro i
  have a := sep i
  have b := h.2.1 i
  have c := eqBoard.mp h.2.2 i
  simp only [dropped,front,has_and,has_or,has_not,has_zero] at c ⊢
  grind

def variables (w : Board) (expose : Bool) : Board :=
  if expose then w &&& near (active w) else active w

def decode (w : Board) (expose : Bool) (x : Board) : Board :=
  if expose then border w &&& ~~~near (w &&& ~~~x) else x

theorem enumerate {w m : Board} (h : Clean w m) (mode : Bool) :
    ∃ x, sub x (variables w mode) ∧ decode w mode x = m := by
  cases mode with
  | false => exact ⟨m,active_sub h,rfl⟩
  | true =>
    refine ⟨w &&& near m,?_,?_⟩
    · intro i hi
      exact (has_and _ _ _).mpr ⟨((has_and _ _ _).mp hi).1,
        near_mono (active_sub h) i ((has_and _ _ _).mp hi).2⟩
    · have e : w &&& ~~~(w &&& near m) = remaining w m := by
        apply extBoard
        simp only [remaining,has_and,has_not]
        grind
      simpa only [decode,ite_true,e] using recover h

end CubeSix
