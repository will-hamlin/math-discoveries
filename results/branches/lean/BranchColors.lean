import BranchGame


namespace Branches
open Longest Longest.Rules Longest.Move
variable {x : Tree} {a : Turn} {as : List Turn} {b d i j m n p q u v : Nat}

theorem total_pair {f : Nat → Int} (g : ∀ p, p ≤ m → 0 ≤ f p)
    (hp : p ≤ m) (hq : q ≤ m) (ne : p ≠ q) : f p + f q ≤ total f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total]
    have prev := fun p (hp : p ≤ m) => g p (by omega)
    by_cases ep : p = m+1
    · have := total_ge prev (b := q) (by omega)
      rw [ep]
      omega
    by_cases eq : q = m+1
    · have := total_ge prev (b := p) (by omega)
      rw [eq]
      omega
    have := ih prev (by omega) (by omega)
    have := g (m+1) (by omega)
    omega

theorem same_color (s : Sound m x) (c : fib.Calm (flat m x))
    (hp : p ≤ m) (hq : q ≤ m) (pos : 0 < u)
    (l : 1 ≤ x p u) (h : 1 ≤ x q u) : p = q := by
  apply Classical.byContradiction
  intro ne
  have a := total_pair (f := fun d => x d u) (fun d hd => (s d hd).1 u) hp hq ne
  have b : flat m x u ≤ 1 := c _
  rw [flat, if_neg (by omega)] at b
  omega

theorem adjacent_can {z : Board} (g : Good z) (l : 1 ≤ z i) (h : 1 ≤ z (i+1)) :
    fib.Enabled z (combine (i+1)) := by
  apply can_combine g (show 1 ≤ i+1 by omega)
  intro u up low
  change i+1 ≤ u+1 at low
  change 1 ≤ _
  have : u = i ∨ u = i+1 := by omega
  rcases this with e | e <;> rw [e] <;> assumption

theorem left_gap {z : Board} {ms : List Move} (c : fib.Calm z)
    (p : fib.Best z (combine j :: ms)) (lt : 1 < j) : z (j-2) < 1 := by
  apply Int.lt_of_not_ge
  intro l
  have mid : 1 ≤ z (j-2+1) :=
    p.head.full (u := j-2+1) (by omega) (show j ≤ j-2+1+1 by omega)
  have sep := apart c (adjacent_can p.head.good l mid) p (by omega)
  change j-2+1+1+1 < j at sep
  omega

theorem right_gap (hp : b ≤ m) (c : fib.Calm (flat m (put x (b,combine j)))) :
    flat m x (j+1) < 1 := by
  rw [flat_put m x (b,combine j) hp] at c
  have h : fib.step (flat m x) (combine j) (j+1) ≤ 1 := c _
  rw [rise] at h
  omega

theorem survives {x : Tree} {b j p u : Nat} (off : u+1 < j ∨ j < u) (h : 1 ≤ x p u) :
    1 ≤ put x (b,combine j) p u := by
  have nn := fib.give_nonneg (combine j) u
  have zero : fib.need (combine j) u = 0 := by
    simp only [fib, need, window]
    grind
  simp only [put, step, change, zero]
  split <;> omega

/-- Consecutive occupied positive boxes on a stable board must be on
    the same branch if the best projected length is still attainable. -/
theorem adjacent {x : Tree} {as : List Turn} (c : Clear m x) (w : Wins m x as)
    (hp : p ≤ m) (hq : q ≤ m) (pos : 0 < u) (l : 1 ≤ x p u) (h : 1 ≤ x q (u+1)) :
    p = q := by
  have stable := flat_clear c w
  have l' := Int.le_trans l (w.1.ge hp _)
  have h' := Int.le_trans h (w.1.ge hq _)
  cases eq : as with
  | nil =>
    rw [eq] at w
    have e := adjacent_can w.1.good l' h'
    have bad := w.2.2.2 [combine (u+1)] (by rw [Legal, Legal]; exact ⟨e,trivial⟩)
    simp at bad
  | cons a ts =>
    obtain ⟨b, mov⟩ := a
    rw [eq] at w
    cases mov with
    | split j =>
      have := c b w.head.1 j
      have en : fib.Enabled (x b) (split j) := w.head.2
      have := en.high
      omega
    | combine j =>
      have hb : b ≤ m := w.head.1
      obtain ⟨t, bs, le, seg, top, cl, sz, _⟩ := sweep c w.head w.tail
      have gap := right_gap hb (flat_clear cl top)
      have left : u+2 ≠ j := by
        intro e
        have low := left_gap (j := j) stable (project_head w) (by omega)
        rw [show j-2 = u by omega] at low
        omega
      have right : u ≠ t := by
        intro e
        rw [e] at h'
        omega
      by_cases inside : j ≤ u+1 ∧ u < t
      · have one := same_color w.1 stable hp hb pos l (seg u inside.1 (by omega))
        have two := same_color w.1 stable hq hb (by omega) h (seg (u+1) (by omega) (by omega))
        exact one.trans two.symm
      · exact adjacent cl top hp hq pos (survives (by omega) l) (survives (by omega) h)
termination_by as.length
decreasing_by subst as; simp; omega

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x : Tree} {a : Turn} {as : List Turn} {b i j m n p q u : Nat}

def Pull (m : Nat) (x : Tree) (as : List Turn) (a : Turn) :=
  ∃ bs, as.Perm (a :: bs) ∧ Wins m x (a :: bs)

theorem separate_low (p b j : Nat) (h : 2 < j) :
    Separate (b,combine j) (p,combine 1) ∧ Separate (b,split j) (p,combine 1) := by
  constructor <;> intro u hu <;> simp only [fib, need, window] <;> grind

theorem pass_low {i : Nat} {as : List Turn} (c : Clear m x)
    (e : Can m x (b,combine i)) (w : Wins m (put x (b,combine i)) as)
    (l : Can m x (p,combine 1)) (hi : 2 < i) (s : Sound m x)
    (smaller : ∀ y (z : List Turn), z.length ≤ as.length → Clear m y →
      Wins m y z → Can m y (p,combine 1) → Pull m y z (p,combine 1)) :
    Pull m (put x (b,combine i)) as (p,combine 1) := by
  have low := e.other s l (separate_low _ _ _ hi).1
  by_cases small : x b (i+1) < 1
  · exact smaller _ _ (Nat.le_refl _) (clear_after c small) w low
  have en : fib.Enabled (x b) (combine i) := e.2
  have sat : fib.c ≤ x b (i+1) := Int.le_of_not_gt small
  have f : Can m (put x (b, combine i)) (b,split (i+1)) := by
    refine ⟨e.1, ?_⟩
    change fib.Enabled (put x (b,combine i) b) (split (i+1))
    rw [put_here]
    apply can_split en.after
    rw [rise]
    omega
  obtain ⟨ws, perm, t⟩ := front_pos w f
  have nxt := t.tail
  rw [up_net _ _ _ en.pos] at nxt
  have en' : Can m x (b,combine (i+1)) := ⟨e.1, next_window (c b e.1) en sat⟩
  have len := perm.length_eq
  simp only [List.length_cons] at len
  have fr := pass_low c en' nxt l (by omega) s
    (fun y z le => smaller y z (by omega))
  rw [← up_net _ _ _ en.pos] at fr
  obtain ⟨bs, perm', v⟩ := fr
  exact ⟨(b,split (i+1)) :: bs, perm.trans ((perm'.cons _).trans (.swap _ _ _)),
    shift_turn t low (separate_low _ _ _ (by omega)).2 perm' v⟩
termination_by as.length
decreasing_by simp only [List.length_cons] at *; omega

theorem root_front {x : Tree} {as : List Turn} (c : Clear m x)
    (w : Wins m x as) (e : Can m x (p,combine 1)) : Pull m x as (p,combine 1) := by
  have low : fib.Enabled (flat m x) (combine 1) := e.project w.1
  have stable := flat_clear c w
  cases eq : as with
  | nil =>
    rw [eq] at w
    have h := w.2.2.2 [combine 1] (by rw [Legal, Legal]; exact ⟨low,trivial⟩)
    simp at h
  | cons a ts =>
    obtain ⟨b, mov⟩ := a
    rw [eq] at w
    cases mov with
    | split j =>
      have := c b w.head.1 j
      have en : fib.Enabled (x b) (split j) := w.head.2
      have := en.high
      omega
    | combine j =>
      have en : fib.Enabled (x b) (combine j) := w.head.2
      by_cases isone : j = 1
      · subst j
        have ep : fib.Enabled (x p) (combine 1) := e.2
        have same := same_color (u := 1) w.1 stable w.head.1 e.1 (by decide)
          (en.full (by decide) (by decide)) (ep.full (by decide) (by decide))
        change b = p at same
        subst b
        exact ⟨ts, .refl _, w⟩
      have sep := apart stable low (j := j) (project_head w) (by have := en.pos; omega)
      have hi : 2 < j := by omega
      have fr := pass_low c w.head w.tail e hi w.1 (by
        intro y zs le cl t h
        exact root_front cl t h)
      obtain ⟨bs, perm, q⟩ := fr
      exact ⟨(b,combine j) :: bs, (perm.cons _).trans (.swap _ _ _),
        shift_turn w e (separate_low _ _ _ hi).1 perm q⟩
termination_by as.length
decreasing_by subst as; simp; omega

theorem clear_of_flat (s : Sound m x) (c : fib.Calm (flat m x)) : Clear m x :=
  fun _ hp u => Int.le_trans (s.ge hp u) (c u)

/-- A root coin joins two otherwise separated runs through a single gap. -/
theorem root_bridge (c : Clear m x) (w : Wins m x as) (hp : p ≤ m) (hq : q ≤ m)
    (root : 1 ≤ x 0 0) (l : 1 ≤ x p 1) (gap : flat m x 2 = 0) (h : 1 ≤ x q 3) :
    p = q := by
  have e : Can m x (p,combine 1) :=
    ⟨hp, adjacent_can (i := 0) (w.1 p hp).1 (by rw [(w.1 p hp).2]; exact root) l⟩
  obtain ⟨bs, _, top⟩ := root_front c w e
  have post : fib.Calm (flat m (put x (p,combine 1))) := by
    rw [flat_put m _ (p,combine 1) hp]
    exact stop_rise (flat_clear c w) (j := 1) (show flat m x 2 < 1 by omega)
  apply adjacent (clear_of_flat top.tail.1 post) top.tail hp hq (u := 2) (by decide)
  · rw [put_here]
    have a := (w.1 p hp).1 2
    have v := rise (x p) fib 1
    change fib.step (x p) (combine 1) 2 = x p 2 + 1 at v
    omega
  · exact survives (by decide) h

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x y : Tree} {a : Turn} {as bs : List Turn} {b d i j m n p q u v : Nat}

/-- Each group of three consecutive positive boxes below a high coin
    contains a coin in that same branch. -/
def Dense (m : Nat) (x : Tree) :=
  ∀ b, b ≤ m → ∀ i, 0 < i → ∀ v, i+2 ≤ v → 1 ≤ x b v →
    ∃ t, i ≤ t ∧ t ≤ i+2 ∧ 1 ≤ x b t

theorem split_output (x : Tree) (b j : Nat) (s : Good (x b)) :
    1 ≤ put x (b,split j) b (j+1) := by
  rw [put_here, split_raise]
  have := s (j+1)
  omega

theorem split_return (x : Tree) (b i : Nat) (s : Good (x b)) (pos : 0 < i) :
    1 ≤ put x (b,split (i+2)) b i := by
  rw [put_here]
  have := s i
  simp only [step, change, need, give, fib]
  grind

theorem old_high (e : Can m x (b,split j)) (hu : 0 < u)
    (live : 1 ≤ put x (b,split j) p u) :
    (1 ≤ x p u) ∨ (p = b ∧ u ≤ j+1 ∧ 1 ≤ x p j) := by
  have en : fib.Enabled (x b) (split j) := e.2
  have src : 1 + 1 ≤ x b j := en.high
  by_cases same : p = b
  · subst p
    rw [put_here] at live
    by_cases lt : u ≤ j+1
    · exact .inr ⟨rfl,lt,by omega⟩
    left
    simp only [step, change, give, need, fib] at live
    grind
  · left
    simpa [put, Nat.ne_of_gt hu, same] using live

theorem Dense.next (z : Dense m x) (s : Sound m x) (e : Can m x (b,split j)) :
    Dense m (put x (b,split j)) := by
  intro d hd i hi v hv live
  by_cases eq : i+2 = v
  · exact ⟨v, by omega, by omega, live⟩
  have before : ∃ t, i ≤ t ∧ t ≤ i+2 ∧ 1 ≤ x d t := by
    rcases old_high e (by omega) live with h | ⟨_,le,a⟩
    · exact z d hd i hi v hv h
    · exact z d hd i hi j (by omega) a
  obtain ⟨t, lo, up, c⟩ := before
  by_cases same : d = b
  · subst d
    by_cases hit : t = j
    · subst t
      by_cases last : j = i+2
      · subst j
        exact ⟨i, by omega, by omega, split_return x b i (s b hd).1 hi⟩
      · exact ⟨j+1, by omega, by omega, split_output x b j (s b hd).1⟩
    · exact ⟨t, lo, up, by rw [put_here]; exact Int.le_trans c (split_rest _ _ _ _ (Ne.symm hit))⟩
  · exact ⟨t,lo,up,by simpa [put,same, show t ≠ 0 by omega] using c⟩

theorem Phase.dense (p : Phase m x as y) (s : Sound m x) (z : Dense m x) : Dense m y := by
  induction p with
  | done => exact z
  | more e _ ih => exact ih (s.after e) (z.next s e)

theorem seed_dense (m n : Nat) : Dense m (seed n) := by
  intro b hb i hi v hv h
  simp [seed, start, dot, show v ≠ 0 by omega] at h

theorem high_same (c : Clear m x) (w : Wins m x as) (z : Dense m x)
    (hp : p ≤ m) (hq : q ≤ m) (lo : 2 ≤ u) (up : u ≤ v)
    (l : 1 ≤ x p u) (h : 1 ≤ x q v) : p = q := by
  by_cases eq : u = v
  · subst v
    exact same_color w.1 (flat_clear c w) hp hq (by omega) l h
  obtain ⟨t, tl, th, live⟩ := z q hq (u-1) (by omega) v (by omega) h
  rcases (show u = t+1 ∨ t = u ∨ t = u+1 by omega) with e | e | e
  · subst u
    exact (adjacent c w hq hp (by omega) live l).symm
  · subst t
    exact same_color w.1 (flat_clear c w) hp hq (by omega) l live
  · subst t
    exact adjacent c w hp hq (by omega) l live

theorem total_active {f : Nat → Int} (h : 1 ≤ total f m) : ∃ b, b ≤ m ∧ 1 ≤ f b := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, h⟩
  | succ m ih =>
    rw [total] at h
    by_cases hi : 1 ≤ f (m+1)
    · exact ⟨m+1, Nat.le_refl _, hi⟩
    obtain ⟨b, hb, eb⟩ := ih (by omega)
    exact ⟨b, by omega, eb⟩

/-- A second occupied branch on the lazy board forces the digits
    0,1,0,1 in the four lowest boxes, in that order. -/
def Pattern (x : Board) := x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1

theorem forced_pattern (c : Clear m x) (w : Wins m x as) (z : Dense m x)
    (hp : p ≤ m) (hq : q ≤ m) (ne : p ≠ q)
    (low : 1 ≤ x p 1) (vh : 2 ≤ v) (high : 1 ≤ x q v) : Pattern (flat m x) := by
  have stable : ∀ u, flat m x u ≤ 1 := flat_clear c w
  have gap : flat m x 2 = 0 := by
    have := w.1.good 2
    apply Classical.byContradiction
    intro no
    have occ : 1 ≤ flat m x 2 := by omega
    change 1 ≤ total (fun d => x d 2) m at occ
    obtain ⟨d, hd, live⟩ := total_active occ
    have e1 := adjacent c w hp hd (by decide) low live
    have e2 := high_same c w z hd hq (Nat.le_refl 2) vh live high
    exact ne (e1.trans e2)
  have three : 1 ≤ x q 3 := by
    have more : 3 ≤ v := by
      have := w.1.ge hq v
      by_cases eq : v = 2
      · subst v
        omega
      · omega
    obtain ⟨t, tl, th, live⟩ := z q hq 1 (by decide) v more high
    have t3 : t = 3 := by
      rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with e | e | e
      · subst t
        exact False.elim (ne (same_color w.1 (flat_clear c w) hp hq (by decide) low live))
      · subst t
        have := w.1.ge hq 2
        omega
      · exact e
    rwa [← t3]
  have root : x 0 0 = 0 := by
    have nn := (w.1 0 (Nat.zero_le _)).1 0
    apply Classical.byContradiction
    intro no
    exact ne (root_bridge c w hp hq (by omega) low gap three)
  exact ⟨by simpa [flat] using root,
    Int.le_antisymm (stable 1) (Int.le_trans low (w.1.ge hp 1)), gap,
    Int.le_antisymm (stable 3) (Int.le_trans three (w.1.ge hq 3))⟩

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x y : Tree} {a : Turn} {as bs : List Turn} {b d i j m n p q u v : Nat}

def Main (m : Nat) (x : Tree) (p : Nat) :=
  ∀ b, b ≤ m → b ≠ p → ∀ i, 2 ≤ i → x b i ≤ 0

def Alone (m : Nat) (x : Tree) (p : Nat) :=
  Main m x p ∧ ∀ b, b ≤ m → b ≠ p → 1 ≤ x b 1 → x 0 0 ≤ 0

theorem select (c : Clear m x) (w : Wins m x as) (z : Dense m x) :
    ∃ p, p ≤ m ∧ Alone m x p ∧
    ∀ b, b ≤ m → b ≠ p → 1 ≤ x b 1 → Pattern (flat m x) := by
  by_cases tall : ∃ p v, p ≤ m ∧ 2 ≤ v ∧ 1 ≤ x p v
  · obtain ⟨p,v,hp,hv,high⟩ := tall
    have main : Main m x p := by
      intro b hb ne i hi
      apply Int.le_of_not_gt
      intro live
      have l : 1 ≤ x b i := by omega
      by_cases le : i ≤ v
      · exact ne (high_same c w z hb hp hi le l high)
      · exact ne (high_same c w z hp hb hv (by omega) high l).symm
    have pat := fun b (hb : b ≤ m) (ne : b ≠ p) (l : 1 ≤ x b 1) =>
      forced_pattern c w z hb hp ne l hv high
    refine ⟨p, hp, ⟨main, ?_⟩, pat⟩
    intro b hb ne l
    have t : x 0 0 = 0 := (pat b hb ne l).1
    omega
  have ex : ∃ p, p ≤ m ∧ ∀ b, b ≤ m → b ≠ p → 1 ≤ x b 1 → False := by
    by_cases found : ∃ p, p ≤ m ∧ 1 ≤ x p 1
    · obtain ⟨p, hp, a⟩ := found
      exact ⟨p, hp, fun _ hb ne l => ne (same_color w.1 (flat_clear c w) hb hp (by decide) l a)⟩
    · exact ⟨0, Nat.zero_le _, fun b hb _ l => found ⟨b, hb, l⟩⟩
  obtain ⟨p, hp, sole⟩ := ex
  have main : Main m x p := by
    intro b hb _ i hi
    apply Int.le_of_not_gt
    exact fun h => tall ⟨b,i,hb,hi,by omega⟩
  exact ⟨p,hp,⟨main,fun b hb ne l => False.elim (sole b hb ne l)⟩,
    fun b hb ne l => False.elim (sole b hb ne l)⟩

theorem Alone.branch (h : Alone m x p) (s : Sound m x) (e : Can m x (b,combine i)) :
    b = p := by
  have a : fib.Enabled (x b) (combine i) := e.2
  have pos := a.pos
  have top : 1 ≤ x b i := a.full (u := i) (by omega) (by omega)
  apply Classical.byContradiction
  intro ne
  by_cases hi : 2 ≤ i
  · have := h.1 b e.1 ne i hi
    omega
  have root : 1 ≤ x b 0 := a.full (u := 0) (by omega) (show i ≤ 0+1 by omega)
  rw [(s b e.1).2] at root
  rw [show i = 1 by omega] at top
  have := h.2 b e.1 ne top
  omega

theorem Alone.put_main (h : Alone m x p) (t : Nat) :
    Alone m (put x (p,combine t)) p := by
  constructor
  · intro b hb ne i hi
    simpa [put, ne, show i ≠ 0 by omega] using h.1 b hb ne i hi
  · intro b hb ne low
    have l : 1 ≤ x b 1 := by simpa [put,ne] using low
    have := h.2 b hb ne l
    have nn := fib.need_nonneg (combine t) 0
    simp only [put, true_or, ↓reduceIte, step, change, give]
    split <;> omega

theorem tail_only {x : Tree} {as : List Turn} (c : Clear m x)
    (w : Wins m x as) (h : Alone m x p) : Only p as := by
  cases eq : as with
  | nil => simp [Only]
  | cons a ts =>
    obtain ⟨b,mov⟩ := a
    rw [eq] at w
    cases mov with
    | split j =>
      have := c b w.head.1 j
      have en : fib.Enabled (x b) (split j) := w.head.2
      have := en.high
      omega
    | combine j =>
      have same := h.branch w.1 w.head
      subst b
      obtain ⟨t,bs,_,_,top,cl,sz,back⟩ := sweep c w.head w.tail
      have main := back (fun a => a.1 = p) (fun _ _ => rfl) (tail_only cl top (h.put_main t))
      intro a ha
      rcases List.mem_cons.mp ha with e | e
      · rw [e]
      · exact main a e
termination_by as.length
decreasing_by subst as; simp; omega

theorem Phase.persist (ph : Phase m x as y) (s : Sound m x) (hb : b ≤ m)
    (pos : 0 < u) (l : 1 ≤ x b u) : ∃ v, u ≤ v ∧ 1 ≤ y b v := by
  induction ph generalizing u with
  | done => exact ⟨u,Nat.le_refl _,l⟩
  | @more x y d j as e _ ih =>
    by_cases same : b = d
    · subst d
      by_cases eq : u = j
      · obtain ⟨v,le,h⟩ := ih (s.after e) (u := j+1) (by omega) (split_output x b j (s b hb).1)
        exact ⟨v,by omega,h⟩
      · apply ih (s.after e) pos
        rw [put_here]
        exact Int.le_trans l (split_rest _ _ _ _ (Ne.symm eq))
    · apply ih (s.after e) pos
      simpa [put,same, show u ≠ 0 by omega] using l

theorem Phase.low_bound (ph : Phase m x as y) (s : Sound m x) (hi : Main m y p)
    (hb : b ≤ m) (ne : b ≠ p) : x b 1 ≤ y b 1 := by
  induction ph with
  | done => exact Int.le_refl _
  | @more x y d j as e ph ih =>
    apply Int.le_trans _ (ih (s.after e) hi)
    by_cases same : b = d
    · subst d
      by_cases eq : j = 1
      · subst j
        obtain ⟨v, up, out⟩ := ph.persist (s.after e) hb (u := 2) (by omega)
          (split_output x b 1 (s b hb).1)
        have := hi b hb ne v up
        omega
      · rw [put_here]
        exact split_rest _ _ _ _ eq
    · simp [put, same]

theorem Phase.only_or_extra (ph : Phase m x as y) (s : Sound m x)
    (hi : Main m y p) (cl : fib.Calm (flat m y)) (g : Sound m y) :
    Only p as ∨
      ∃ q zs, q ≤ m ∧ q ≠ p ∧ as.Perm ((q,split 0) :: zs) ∧
        Only p zs ∧ 1 ≤ y q 1 ∧ x q 1 ≤ 0 := by
  induction ph with
  | done => exact .inl (by simp [Only])
  | @more x y b j as e ph ih =>
    have rest := ih (s.after e) hi cl g
    by_cases eq : b = p
    · subst b
      rcases rest with o | ⟨q,zs,hq,ne,perm,only,live,empty⟩
      · left
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · rw [h]
        · exact o a h
      · right
        refine ⟨q,(p,split j)::zs,hq,ne,(perm.cons _).trans (.swap _ _ _),?_,live,?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with h | h
          · rw [h]
          · exact only a h
        · simpa [put,ne] using empty
    · have hb : b ≤ m := e.1
      obtain ⟨v, up, out⟩ := ph.persist (s.after e) hb (u := j+1) (by omega)
        (split_output x b j (s b hb).1)
      have top : v < 2 := Nat.lt_of_not_ge (fun hv => by have := hi b hb eq v hv; omega)
      have one : v = 1 := by omega
      have zero : j = 0 := by omega
      subst j
      subst v
      have nn := (s b hb).1 1
      have inc : put x (b,split 0) b 1 = x b 1 + 1 := by
        rw [put_here]
        exact split_raise _ _ _
      have cap : x b 1 ≤ 0 := by
        have := ph.low_bound (s.after e) hi hb eq
        have := g.ge hb 1
        have upper : flat m y 1 ≤ 1 := cl 1
        omega
      rcases rest with o | ⟨q,zs,hq,ne,_,_,live,empty⟩
      · exact .inr ⟨b,as,hb,eq,.refl _,o,out,cap⟩
      · have same := same_color g cl hb hq (by decide) out live
        subst q
        omega

end Branches
