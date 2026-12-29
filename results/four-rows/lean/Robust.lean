import Frame

/-! A protected local loss can be used as a component of a larger play.
The board's other marks may have arbitrary effects elsewhere, including
touching several pieces at once. Their local contacts must lie in e. -/
namespace Strip
set_option linter.unusedSimpArgs false

def Robust (n : Nat) (x : Pos) (e : Nat) : Prop :=
  ∀ s : Pos, s.Valid → Inside x s → Ports x e s → s.size ≤ n →
    ¬Wins (outside x s) → ¬Wins s

def push (x : Pos) (m p : Nat) := advance x m (expose x m ||| p)

def Replies (known : Pos → Nat → Prop) (x : Pos) (e : Nat) : Prop :=
  ∀ m p : Nat, sub m x.b → sub p e → m ||| p ≠ 0 →
    clean (push x m p) → ∃ r, legal (push x m p) r ∧
      known (play (push x m p) r) (e &&& (play (push x m p) r).w)

variable {x y s : Pos} {e f m n : Nat}

theorem Ports.mono (p : Ports x e s) (h : sub e f) : Ports x f s :=
  sub.trans p h

theorem external_win (hs : s.Valid) (h : Inside x s) (p : Ports x e s)
    (limit : s.size ≤ n) (known : Robust n x e) (a : Wins (outside x s)) :
    ∃ q, legal s q ∧ sub q (outside x s).b ∧ ¬Wins (play s q) := by
  obtain ⟨q,hq,loseq⟩ := (wins (outside_valid hs x)).mp a
  have le : legal s q := ⟨hq.1,hq.2.trans (diff_sub _ _)⟩
  refine ⟨q,le,hq.2,?_⟩
  obtain ⟨eq,rest⟩ := external_step hs h hq.2
  have a' := h.next q
  have b' := p.next h q
  rw [eq] at a' b'
  exact known _ (play_valid hs q) a' (b'.mono (inter_left _ _))
    (Nat.le_trans (Nat.le_of_lt (smaller hs le)) limit) (rest.symm ▸ loseq)

/-- Make a local reply. Any released marks are now counted outside.
If the outside wins, add its winning move on the same turn. None of those
stones was made playable by the local reply. -/
theorem local_win (hs : s.Valid) (h : Inside x s) (p : Ports x e s)
    (limit : s.size ≤ n) (r : Nat) (hr : legal x r)
    (known : Robust n (play x r) (e &&& (play x r).w)) : Wins s := by
  have global : legal s r := ⟨hr.1,hr.2.trans h.b⟩
  have a := h.local_step hr.2
  have b := p.next h r
  rw [project_eq hr.2] at b
  have le := Nat.le_trans (Nat.le_of_lt (smaller hs global)) limit
  by_cases win : Wins (outside (play x r) (play s r))
  · obtain ⟨q,_,hq,hwin⟩ := external_win (play_valid hs r) a b le known win
    have hsub := hq.trans (h.released hr.2)
    apply wins_reply hs (m := r ||| q) ⟨or_ne hr.1 q,union_sub global.2 hsub⟩
    rwa [play_both hs r hsub]
  · exact wins_reply hs global (known _ (play_valid hs r) a b le win)

def foreign (x : Pos) (m : Nat) := x.w &&& near (m ∖ₘ x.b)

theorem project_push (x : Pos) (m : Nat) :
    project x m = push x (m &&& x.b) (foreign x m) := by
  have e : m = (m &&& x.b) ||| (m ∖ₘ x.b) := by
    apply ext
    intro i
    simp only [hor,hand,hdiff]
    grind
  have a := congrArg near e
  rw [near_or] at a
  unfold project push expose foreign
  rw [a,Nat.and_or_distrib_left]

theorem inactive (h : m &&& x.b ||| foreign x m = 0) :
    apart m x.b ∧ apart x.w (near m) := by
  have a : apart m x.b := sub_zero (h ▸ incl_left _ _)
  have b : foreign x m = 0 := sub_zero (h ▸ incl_right _ _)
  have c : m ∖ₘ x.b = m := by
    apply ext
    intro i
    have ha := disjoint.mp a i
    simp only [hdiff]
    grind
  unfold foreign at b
  rw [c] at b
  exact ⟨a,b⟩

theorem active_port (h : sub m s.b) (p : Ports x e s) : sub (foreign x m) e := by
  have a : sub (m ∖ₘ x.b) (s.b ∖ₘ x.b) :=
    sub_diff ((diff_sub _ _).trans h) (apart_diff _ _)
  apply sub.trans _ p
  apply subset.mpr
  intro i
  have := subset.mp (mono a) i
  simp only [foreign,hand]
  grind

theorem robust_step (known : Robust n x e) (cert : Replies (Robust n) x e) :
    Robust (n+1) x e := by
  intro s hs h p limit loss
  apply lose hs
  intro m hm
  have lim : (play s m).size ≤ n := by have := smaller hs hm; omega
  have hs' := play_valid hs m
  have a := h.next m
  have b := p.next h m
  by_cases empty : m &&& x.b ||| foreign x m = 0
  · obtain ⟨u,v⟩ := inactive empty
    have he := outside_move hm.2 u v
    obtain ⟨eq,rest⟩ := external_step hs h he
    rw [eq] at a b
    have wo : Wins (outside x (play s m)) := by
      rw [rest]
      exact Classical.byContradiction fun l => loss
        (wins_reply (outside_valid hs x) ⟨hm.1,he⟩ l)
    obtain ⟨q,hq,_,z⟩ := external_win hs' a (b.mono (inter_left _ _)) lim known wo
    exact wins_reply hs' hq z
  by_cases clean' : clean (play s m)
  · have cx := clean_inside a clean'
    rw [project_push] at cx a b
    obtain ⟨r,hr,good⟩ := cert _ _ (inter_right _ _) (active_port hm.2 p) empty cx
    exact local_win hs' a (b.mono (inter_left _ _)) lim _ hr good
  · exact win_spare hs' clean'

theorem robust_zero (x : Pos) (e : Nat) : Robust 0 x e := by
  intro s hs _ _ limit _
  apply lose hs
  intro m hm
  have := smaller hs hm
  omega

theorem robust_inert {w n : Nat} : Robust n ⟨w,0⟩ 0 := by
  induction n with
  | zero => exact robust_zero _ _
  | succ n ih =>
    apply robust_step ih
    intro m p hm hp hn
    exact (hn (by rw [sub_zero hm,sub_zero hp]; decide)).elim

theorem robust_loss {x : Pos} (h : x.Valid) (known : Robust x.size x 0) : ¬Wins x := by
  have a : Inside x x := by
    refine ⟨sub_self _,sub_self _,?_⟩
    rw [diff_zero.mpr (sub_self _)]
    simp [apart]
  have b : Ports x 0 x := by
    unfold Ports
    rw [diff_zero.mpr (sub_self _),near_zero,Nat.and_zero]
    exact sub_self _
  apply known _ h a b (Nat.le_refl _)
  apply lose (outside_valid h _)
  intro m hm
  have le := hm.2
  unfold outside at le
  dsimp only at le
  rw [diff_zero.mpr (incl_left _ _)] at le
  exact (hm.1 (sub_zero le)).elim

end Strip
