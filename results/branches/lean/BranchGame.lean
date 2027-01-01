import Strategy


/-! A shared root with branches 0 through m. Each branch stores a copy of
    the root count. The agreement invariant is preserved by every move. -/
namespace Branches

open Longest Longest.Rules Longest.Move

def fib : Rules := ⟨1, 1, by decide, by decide⟩

abbrev Tree := Nat → Board
abbrev Turn := Nat × Move

def total (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => total f n + f (n+1)

def flat (m : Nat) (x : Tree) : Board :=
  fun u => if u = 0 then x 0 0 else total (fun b => x b u) m

def Sound (m : Nat) (x : Tree) : Prop :=
  ∀ b, b ≤ m → Good (x b) ∧ x b 0 = x 0 0

def Clear (m : Nat) (x : Tree) := ∀ b, b ≤ m → fib.Calm (x b)

def put (x : Tree) (a : Turn) : Tree :=
  fun b u => if u = 0 ∨ b = a.1 then fib.step (x b) a.2 u else x b u

def Can (m : Nat) (x : Tree) (a : Turn) : Prop := a.1 ≤ m ∧ fib.Enabled (x a.1) a.2

def Play (m : Nat) (x : Tree) : List Turn → Prop
  | [] => True
  | a :: as => Can m x a ∧ Play m (put x a) as

def Top (m : Nat) (x : Tree) (as : List Turn) :=
  Play m x as ∧ ∀ bs, Play m x bs → bs.length ≤ as.length

def Wins (m : Nat) (x : Tree) (as : List Turn) :=
  Sound m x ∧ Play m x as ∧ fib.Best (flat m x) (as.map Prod.snd)

def seed (n : Nat) : Tree := fun _ => start n

variable {x : Tree} {a t : Turn} {as bs : List Turn} {b i j m n u : Nat}

theorem total_add (f : Nat → Int) (d : Int) (h : b ≤ m) :
    total (fun p => if p = b then f p + d else f p) m = total f m + d := by
  have none : ∀ q, q < b →
      total (fun p => if p = b then f p + d else f p) q = total f q := by
    intro q
    induction q with
    | zero => intro h; simp [total, show 0 ≠ b by omega]
    | succ q ih =>
      intro lt
      rw [total, total, ih (by omega), if_neg (by omega)]
  induction m with
  | zero => simp [total, show b = 0 by omega]
  | succ m ih =>
    rw [total, total]
    by_cases e : m+1 = b
    · rw [none m (by omega), if_pos e]
      omega
    · rw [ih (by omega), if_neg e]
      omega

theorem total_ge {f : Nat → Int} (g : ∀ p, p ≤ m → 0 ≤ f p) (h : b ≤ m) :
    f b ≤ total f m := by
  induction m generalizing b with
  | zero => simp [total, show b = 0 by omega]
  | succ m ih =>
    rw [total]
    have prev := fun p (hp : p ≤ m) => g p (by omega)
    by_cases e : m+1 = b
    · have := ih prev (Nat.zero_le m)
      have := g 0 (by omega)
      rw [← e]
      omega
    · have := ih prev (show b ≤ m by omega)
      have := g (m+1) (by omega)
      omega

theorem Sound.ge (s : Sound m x) (hb : b ≤ m) (u : Nat) : x b u ≤ flat m x u := by
  unfold flat
  split
  · next e => subst u; rw [(s b hb).2]; exact Int.le_refl _
  · exact total_ge (f := fun p => x p u) (fun p hp => (s p hp).1 u) hb

theorem Sound.good (s : Sound m x) : Good (flat m x) :=
  fun u => Int.le_trans ((s 0 (Nat.zero_le _)).1 u) (s.ge (Nat.zero_le _) u)

theorem flat_put (m : Nat) (x : Tree) (a : Turn) (h : a.1 ≤ m) :
    flat m (put x a) = fib.step (flat m x) a.2 := by
  funext u
  by_cases e : u = 0
  · simp [flat, put, e, step]
  · simp only [flat, put, if_neg e, e, false_or, step]
    exact total_add (fun p => x p u) _ h

theorem Sound.after (s : Sound m x) (e : Can m x a) : Sound m (put x a) := by
  intro p hp
  constructor
  · intro u
    have := (s p hp).1 u
    unfold put
    split
    · next cond =>
      rcases cond with zero | same
      · subst u
        unfold step
        rw [(s p hp).2, ← (s a.1 e.1).2]
        exact e.2.after 0
      · subst p
        exact e.2.after u
    · assumption
  · simp [put, step, (s p hp).2]

theorem Can.project (e : Can m x a) (s : Sound m x) : fib.Enabled (flat m x) a.2 :=
  ⟨e.2.1, fun u => Int.le_trans (e.2.2 u) (s.ge e.1 u)⟩

theorem Play.project (p : Play m x as) (s : Sound m x) :
    fib.Legal (flat m x) (as.map Prod.snd) := by
  induction as generalizing x with
  | nil => simp [Legal]
  | cons t ts ih =>
    rw [Play] at p
    rw [List.map_cons, Legal, ← flat_put m x t p.1.1]
    exact ⟨p.1.project s, ih p.2 (s.after p.1)⟩

theorem seed_sound (m n : Nat) : Sound m (seed n) :=
  fun _ _ => ⟨start_good _, rfl⟩

theorem flat_seed (m n : Nat) : flat m (seed n) = start n := by
  funext u
  by_cases z : u = 0
  · simp [flat, z, seed]
  · induction m with
    | zero => simp [flat, seed, total, z]
    | succ m ih =>
      simp only [flat, if_neg z, total, seed, start, dot] at ih ⊢
      omega

theorem one_branch {ms : List Move} (p : fib.Legal (x b) ms) (hb : b ≤ m) :
    Play m x (ms.map fun z => (b,z)) := by
  induction ms generalizing x with
  | nil => simp [Play]
  | cons z zs ih =>
    rw [Legal] at p
    rw [List.map_cons, Play]
    have eq : put x (b,z) b = fib.step (x b) z := by funext u; simp [put]
    exact ⟨⟨hb,p.1⟩, ih (by rw [eq]; exact p.2)⟩

theorem Wins.top (w : Wins m x as) : Top m x as := by
  refine ⟨w.2.1, fun bs hb => ?_⟩
  simpa using w.2.2.2 _ (hb.project w.1)

theorem optimum : Top m (seed n) as ↔ Wins m (seed n) as := by
  refine ⟨fun h => ⟨seed_sound _ _, h.1, h.1.project (seed_sound _ _), ?_⟩, Wins.top⟩
  intro ms p
  rw [flat_seed] at p
  have l := one_branch (x := seed n) (b := 0) p (Nat.zero_le m)
  simpa using h.2 _ l

theorem all_counts (p : Top m (seed n) as) (q : Top m (seed n) bs) :
    (as.map Prod.snd).Perm (bs.map Prod.snd) := by
  have f : Budget (flat m (seed n)) (4*n) := by rw [flat_seed]; exact start_budget _
  exact uniqueness f (optimum.mp p).2.2 (optimum.mp q).2.2

theorem Wins.head (w : Wins m x (a :: as)) : Can m x a := by
  have := w.2.1
  rw [Play] at this
  exact this.1

theorem Wins.tail (w : Wins m x (a :: as)) : Wins m (put x a) as := by
  have h := w.2.1
  rw [Play] at h
  have z := w.2.2
  rw [List.map_cons] at z
  exact ⟨w.1.after w.head, h.2, by rw [flat_put _ _ _ w.head.1]; exact z.tail⟩

theorem Wins.reorder (w : Wins m x as) (p : as.Perm bs) (l : Play m x bs) :
    Wins m x bs := ⟨w.1, l, w.2.2.reorder (p.map _) (l.project w.1)⟩

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x : Tree} {a t : Turn} {as bs : List Turn} {b d i j m n u : Nat}

theorem put_commute (x : Tree) (a t : Turn) :
    put (put x a) t = put (put x t) a := by
  funext p u
  simp only [put, step]
  grind

def Separate (a t : Turn) : Prop :=
  ∀ u, (u = 0 ∨ a.1 = t.1) → fib.need a.2 u = 0 ∨ fib.need t.2 u = 0

theorem Separate.sym (p : Separate a t) : Separate t a :=
  fun u hu => (p u (by grind)).symm

theorem Can.other (e : Can m x a) (s : Sound m x) (c : Can m x t) (sep : Separate a t) :
    Can m (put x a) t := by
  refine ⟨c.1, c.2.1, fun u => ?_⟩
  have := c.2.2 u
  unfold put
  split
  · next cond =>
    have dis := sep u (by grind)
    have h : fib.need a.2 u ≤ x t.1 u := by
      rcases cond with zero | same
      · subst u
        rw [(s t.1 c.1).2, ← (s a.1 e.1).2]
        exact e.2.2 0
      · rw [same]
        exact e.2.2 u
    have := fib.give_nonneg a.2 u
    unfold step change
    omega
  · assumption

theorem shift_turn (w : Wins m x (a :: as)) (c : Can m x t) (sep : Separate a t)
    (p : as.Perm (t :: bs)) (q : Wins m (put x a) (t :: bs)) :
    Wins m x (t :: a :: bs) := by
  apply w.reorder ((p.cons _).trans (.swap _ _ _))
  rw [Play, Play, put_commute]
  exact ⟨c, c.other w.1 w.head sep.sym, q.tail.2.1⟩

/-- Move a split to the front with its original label. At the shared root
    choose the branch of the first later root split. -/
theorem front (w : Wins m x as) (e : Can m x (b, split j)) :
    ∃ d bs, (j = 0 ∨ d = b) ∧ as.Perm ((d,split j) :: bs) ∧
      Wins m x ((d,split j) :: bs) := by
  induction as generalizing x with
  | nil =>
    have h := w.2.2.2 [split j] (by rw [Legal, Legal]; exact ⟨e.project w.1, trivial⟩)
    simp at h
  | cons a as ih =>
    by_cases same : a.2 = split j ∧ (j = 0 ∨ a.1 = b)
    · have eq : (a.1, split j) = a := by rw [← same.1]
      exact ⟨a.1, as, same.2, by rw [eq], by rw [eq]; exact w⟩
    have dis : ∀ d, j = 0 ∨ d = b → Separate a (d,split j) := by
      intro d hd u hu
      by_cases eq : j = u
      · subst u
        left
        have b' := w.2.2
        rw [List.map_cons] at b'
        cases ha : a.2 with
        | split i =>
          have ne : i ≠ j := by
            intro eq
            subst i
            apply same
            exact ⟨ha, by simp only at hu; grind⟩
          exact if_neg ne
        | combine i =>
          rw [ha] at b'
          exact no_touch b' (e.project w.1)
      · exact .inr (if_neg eq)
    obtain ⟨d, bs, hd, perm, best⟩ :=
      ih w.tail (w.head.other w.1 e (dis b (.inr rfl)))
    have c : Can m x (d,split j) := by
      rcases hd with zero | eq
      · subst j
        have dd : d ≤ m := best.head.1
        refine ⟨dd, can_split (w.1 d dd).1 ?_⟩
        change fib.c + 1 ≤ x d 0
        rw [(w.1 d dd).2, ← (w.1 b e.1).2]
        exact e.2.high
      · rwa [eq]
    exact ⟨d, a :: bs, hd, (perm.cons _).trans (.swap _ _ _),
      shift_turn w c (dis d hd) perm best⟩

theorem front_pos (w : Wins m x as) (e : Can m x (b,split (j+1))) :
    ∃ bs, as.Perm ((b,split (j+1)) :: bs) ∧ Wins m x ((b,split (j+1)) :: bs) := by
  obtain ⟨d, bs, hd, p, h⟩ := front w e
  have same : d = b := by omega
  subst d
  exact ⟨bs,p,h⟩

theorem project_head (w : Wins m x (a :: as)) :
    fib.Best (flat m x) (a.2 :: as.map Prod.snd) := by
  simpa using w.2.2

/-- In a projected longest play starting with a combine, duplicates farther
    up the same occupied run would propagate down to one of its inputs. -/
theorem single_run {z : Board} {ms : List Move} (h : fib.Best z (combine j :: ms))
    (lo : j ≤ i+1) (full : ∀ v, j ≤ v+1 → v ≤ i → 1 ≤ z v) : z i ≤ 1 := by
  induction i using Nat.strongRecOn generalizing z ms with
  | ind i ih =>
    apply Int.le_of_not_gt
    intro high
    have s : fib.Enabled z (split i) :=
      can_split h.head.good (by change (1 : Int) + 1 ≤ z i; omega)
    have off := no_touch h s
    have far : j < i := by
      simp only [fib, need, window] at off
      grind
    have pos := h.head.pos
    have dis : ∀ u, fib.need (combine j) u = 0 ∨ fib.need (split i) u = 0 := by
      intro u
      by_cases eq : u = i
      · exact .inl (eq.symm ▸ off)
      · exact .inr (if_neg (Ne.symm eq))
    obtain ⟨ws, p, q⟩ := split_front h.tail (disjoint_step h.head s dis)
    have perm := (p.cons (combine j)).trans (List.Perm.swap (split i) _ ws)
    have nxt := (h.reorder perm (swap h.head s dis (by
      rw [Legal]; exact ⟨h.head,q.1⟩))).tail
    have bound := ih (i-2) (by omega) nxt (by omega) (by
      intro v fromj le
      exact Int.le_trans (full v fromj (by omega)) (split_rest _ _ _ _ (by omega)))
    have hv := full (i-2) (by omega) (by omega)
    simp only [step, change, give, need, fib] at bound
    grind

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x : Tree} {a t : Turn} {as bs : List Turn} {b d i j m n u : Nat}

theorem put_here (x : Tree) (b : Nat) (m : Move) :
    put x (b,m) b = fib.step (x b) m := by funext u; simp [put]

theorem up_net (x : Tree) (b i : Nat) (h : 0 < i) :
    put (put x (b, combine i)) (b,split (i+1)) = put x (b,combine (i+1)) := by
  funext d u
  by_cases active : u = 0 ∨ d = b
  · have v := congrFun (forward (x d) fib i h) u
    simp only [put, if_pos active, step]
    exact v
  · simp only [put, if_neg active]

theorem clear_after (c : Clear m x) (small : x b (i+1) < 1) :
    Clear m (put x (b, combine i)) := by
  intro p hp u
  have := c p hp u
  by_cases up : u = i+1
  · subst u
    by_cases eq : p = b
    · subst p
      rw [put_here, rise]
      change _ ≤ (1 : Int)
      omega
    · simp [put, eq, this]
  · have nn := fib.need_nonneg (combine i) u
    simp only [put, step, change, give, if_neg up]
    split <;> omega

def Only (b : Nat) (as : List Turn) := ∀ a ∈ as, a.1 = b

/-- Follow every split forced on the branch of the first combine.
    Each such step raises the effective combine by one box. -/
theorem sweep {i : Nat} {as : List Turn} (c : Clear m x)
    (e : Can m x (b,combine i)) (w : Wins m (put x (b,combine i)) as) :
    ∃ t bs, i ≤ t ∧ (∀ v, i ≤ v+1 → v ≤ t → 1 ≤ x b v) ∧
      Wins m (put x (b,combine t)) bs ∧ Clear m (put x (b,combine t)) ∧
      bs.length ≤ as.length ∧
      (∀ P : Turn → Prop, (∀ j, i < j → P (b,split j)) →
        (∀ a ∈ bs, P a) → ∀ a ∈ as, P a) := by
  have en : fib.Enabled (x b) (combine i) := e.2
  have win : ∀ v, i ≤ v+1 → v ≤ i → 1 ≤ x b v :=
    fun _ lo hi => en.full hi lo
  by_cases small : x b (i+1) < 1
  · exact ⟨i, as, Nat.le_refl _, win, w, clear_after c small, Nat.le_refl _, fun _ _ h => h⟩
  have sat : fib.c ≤ x b (i+1) := Int.le_of_not_gt small
  have f : Can m (put x (b,combine i)) (b,split (i+1)) := by
    refine ⟨e.1, ?_⟩
    change fib.Enabled (put x (b,combine i) b) (split (i+1))
    rw [put_here]
    apply can_split en.after
    rw [rise]
    omega
  obtain ⟨ws, p, q⟩ := front_pos w f
  have nxt := q.tail
  rw [up_net _ _ _ en.pos] at nxt
  have en' : Can m x (b,combine (i+1)) := ⟨e.1, next_window (c b e.1) en sat⟩
  have len := p.length_eq
  simp only [List.length_cons] at len
  obtain ⟨t, bs, it, seg, good, cl, le, copy⟩ := sweep c en' nxt
  refine ⟨t, bs, by omega, ?_, good, cl, by omega, ?_⟩
  · intro v lo hi
    by_cases eq : v ≤ i
    · exact win v lo eq
    · exact seg v (by omega) hi
  · intro P stepGood mono a ha
    rcases List.mem_cons.mp (p.mem_iff.mp ha) with eq | mem
    · rw [eq]
      exact stepGood _ (by omega)
    · exact copy P (fun j lt => stepGood j (by omega)) mono a mem
termination_by as.length
decreasing_by simp only [List.length_cons] at *; omega

/-- A branchwise stable position with a maximum-length projection is
    already stable after forgetting all branch labels. -/
theorem flat_clear {x : Tree} {as : List Turn} (c : Clear m x) (w : Wins m x as) :
    fib.Calm (flat m x) := by
  cases eq : as with
  | nil =>
    rw [eq] at w
    intro u
    apply Int.le_of_not_gt
    intro hi
    have bad := w.2.2.2 [split u] (by
      rw [Legal, Legal]
      exact ⟨can_split w.1.good (by omega), trivial⟩)
    simp at bad
  | cons a ts =>
    obtain ⟨b, q⟩ := a
    rw [eq] at w
    cases q with
    | split j =>
      have := c b w.head.1 j
      have en : fib.Enabled (x b) (split j) := w.head.2
      have := en.high
      omega
    | combine j =>
      obtain ⟨t, bs, le, seg, h, cl, sz, _⟩ := sweep c w.head w.tail
      have tail := flat_clear cl h
      rw [flat_put m x (b,combine t) w.head.1] at tail
      intro u
      by_cases run : j ≤ u+1 ∧ u ≤ t
      · exact single_run (j := j) (project_head w) run.1 (by
          intro v lo hi
          exact Int.le_trans (seg v lo (by omega)) (w.1.ge w.head.1 v))
      · have zero : fib.need (combine t) u = 0 := by
          simp only [need, window, fib]
          grind
        have nn := fib.give_nonneg (combine t) u
        specialize tail u
        simp only [step, change, zero] at tail
        omega
termination_by as.length
decreasing_by subst as; simp; omega

/-- A concrete split-only prefix in which every branch label is retained. -/
inductive Phase (m : Nat) : Tree → List Turn → Tree → Prop where
  | done {x : Tree} (c : Clear m x) : Phase m x [] x
  | more {x y : Tree} {b j : Nat} {as : List Turn}
      (e : Can m x (b,split j)) (z : Phase m (put x (b,split j)) as y) :
      Phase m x ((b,split j) :: as) y

theorem Phase.project {y : Tree} (p : Phase m x as y) (s : Sound m x)
    (q : fib.Calm (flat m y)) : fib.Lazy (flat m x) (as.map Prod.snd) (flat m y) := by
  induction p with
  | done => exact .done q
  | more e _ ih =>
    have a := ih (s.after e) q
    rw [flat_put _ _ _ e.1] at a
    exact .next (e.project s) a

theorem phases {x : Tree} {as : List Turn} (w : Wins m x as) :
    ∃ ps y ts, as.Perm (ps ++ ts) ∧ Wins m x (ps ++ ts) ∧
      Phase m x ps y ∧ Wins m y ts ∧ fib.Lazy (flat m x) (ps.map Prod.snd) (flat m y) := by
  by_cases c : Clear m x
  · exact ⟨[], x, as, .refl _, w, .done c, w, .done (flat_clear c w)⟩
  have ex : ∃ b j, Can m x (b,split j) := by
    apply Classical.byContradiction
    intro none
    apply c
    intro b hb j
    exact Int.le_of_not_gt (fun hi => none ⟨b,j,hb,can_split (x := x b) (j := j) (w.1 b hb).1 (by omega)⟩)
  obtain ⟨b, j, e⟩ := ex
  obtain ⟨d, bs, _, perm, v⟩ := front w e
  obtain ⟨ps, y, ts, p, head, ph, tail, l⟩ := phases v.tail
  have t := perm.trans (p.cons _)
  have ph' := Phase.more v.head ph
  refine ⟨(d,split j) :: ps, y, ts, t, w.reorder t ?_, ph', tail, ph'.project w.1 l.calm⟩
  rw [List.cons_append, Play]
  exact ⟨v.head,head.2.1⟩
termination_by as.length
decreasing_by have := perm.length_eq; simp only [List.length_cons] at *; omega

theorem label_factorization (h : Top m (seed n) as) :
    ∃ ps y ts, as.Perm (ps ++ ts) ∧ Top m (seed n) (ps ++ ts) ∧
      Phase m (seed n) ps y ∧ Wins m y ts ∧ fib.Lazy (start n) (ps.map Prod.snd) (flat m y) := by
  obtain ⟨ps,y,ts,p,w,q,t,l⟩ := phases (optimum.mp h)
  rw [flat_seed] at l
  exact ⟨ps,y,ts,p,w.top,q,t,l⟩

end Branches
