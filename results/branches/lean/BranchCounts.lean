import BranchColors


namespace Branches
open Longest Longest.Rules Longest.Move
variable {x y : Tree} {a : Turn} {as bs : List Turn} {b d i j m n p q u v : Nat}

theorem Only.join (a : Only p as) (b : Only p bs) : Only p (as ++ bs) := by
  intro w hw
  rcases List.mem_append.mp hw with l | r
  · exact a w l
  · exact b w r

/-- All turns occur on one branch, with the possible exception of a
    single move on units. Its presence determines four low lazy digits. -/
theorem rigidity {ms : List Move} {z : Board} (lazy : fib.Lazy (start n) ms z)
    (h : Top m (seed n) as) :
    ∃ p, p ≤ m ∧ (Only p as ∨
      (Pattern z ∧ ∃ q zs, q ≤ m ∧ q ≠ p ∧ as.Perm ((q,split 0) :: zs) ∧ Only p zs)) := by
  obtain ⟨ps,y,ts,perm,_,ph,w,l⟩ := label_factorization h
  have c := clear_of_flat w.1 l.calm
  obtain ⟨p,hp,solo,pat⟩ := select c w (ph.dense (seed_sound _ _) (seed_dense _ _))
  have tail := tail_only c w solo
  refine ⟨p,hp,?_⟩
  rcases ph.only_or_extra (seed_sound _ _) solo.1 l.calm w.1 with a |
    ⟨q,zs,hq,ne,o,one,live,_⟩
  · exact .inl (fun t ht => (a.join tail) t (perm.mem_iff.mp ht))
  · have eq := (lazy_unique lazy l).1
    exact .inr ⟨eq.symm ▸ pat q hq ne live, q, zs ++ ts, hq, ne, perm.trans
      (o.append_right ts), one.join tail⟩

theorem untouched {x : Tree} {as : List Turn} (c : Clear m x) (w : Wins m x as)
    (zero : flat m x 0 = 0) (two : flat m x 2 = 0) :
    ∀ a ∈ as, fib.need a.2 1 = 0 := by
  cases eq : as with
  | nil => simp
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
      have e : fib.Enabled (flat m x) (combine j) := w.head.project w.1
      have hj : 4 ≤ j := by
        have pos := e.pos
        have a := e.2 0
        have t := e.2 2
        simp only [fib, need, window] at a t
        grind
      obtain ⟨t,bs,le,_,top,cl,sz,back⟩ := sweep c w.head w.tail
      have keep : ∀ u, u ≤ 2 → flat m (put x (b,combine t)) u = flat m x u := by
        intro u hu
        rw [flat_put m x (b,combine t) w.head.1]
        exact low_fixed (r := fib) (i := 2) (j := t) (show 2+1 < t by omega) hu
      have low := untouched cl top ((keep 0 (by decide)).trans zero)
        ((keep 2 (by decide)).trans two)
      have copy := back (fun v => fib.need v.2 1 = 0)
        (fun k hk => by change (if k = 1 then fib.c + 1 else 0) = 0; rw [if_neg (by omega)]) low
      intro a ha
      rcases List.mem_cons.mp ha with e | mem
      · rw [e]
        simp only [need, fib, window]
        grind
      · exact copy _ mem
termination_by as.length
decreasing_by subst as; simp; omega

theorem flat_single (z : Board) : flat 0 (fun _ => z) = z := by
  funext u
  simp [flat, total]
  intro h
  rw [h]

theorem cold_end {z : Board} {ms : List Move} (g : Good z) (c : fib.Calm z)
    (p : Pattern z) (h : fib.Best z ms) : ∀ v ∈ ms, fib.need v 1 = 0 := by
  let x : Tree := fun _ => z
  let turns := ms.map (fun t => (0,t))
  have w : Wins 0 x turns := by
    refine ⟨fun _ _ => ⟨g,rfl⟩, one_branch (x := x) h.1 (Nat.le_refl _), ?_⟩
    simpa [x, turns, flat_single, List.map_map, Function.comp_def] using h
  have cl : Clear 0 x := fun _ _ => c
  have eq : flat 0 x = z := flat_single z
  intro v hv
  exact untouched cl w (by rw [eq]; exact p.1) (by rw [eq]; exact p.2.2.1)
    (0,v) (List.mem_map.mpr ⟨v,hv,rfl⟩)

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move
variable {x : Tree} {as : List Turn} {b m n p q : Nat} {z y : Board} {ms ts : List Move}

theorem mark (l : fib.Lazy z ms y) (end0 : y 0 = 0) (end2 : y 2 = 0) :
    (z 0 = 0 ∧ z 2 = 0 ∧ ∀ a ∈ ms, fib.need a 1 = 0) ∨
    ∃ pre post, ms = pre ++ split 0 :: post ∧ ∀ a ∈ post, fib.need a 1 = 0 := by
  induction l with
  | done => exact .inl ⟨end0,end2,by simp⟩
  | @next x y j ms e l ih =>
    rcases ih end0 end2 with ⟨zero,two,safe⟩ | ⟨pre,post,eq,ok⟩
    · by_cases root : j = 0
      · subst j
        exact .inr ⟨[],ms,rfl,safe⟩
      have not1 : j ≠ 1 := by
        intro hit
        subst j
        have inc := split_raise x 1 fib
        have := e.good 2
        change fib.step x (split 1) 2 = x 2 + 1 at inc
        omega
      have not2 : j ≠ 2 := by
        intro hit
        subst j
        have inc : fib.step x (split 2) 0 = x 0 + 1 := by
          simp [fib, step, change, give, need]
        have := e.good 0
        omega
      have a := split_rest x j 0 fib root
      have t := split_rest x j 2 fib not2
      have := e.good 0
      have := e.good 2
      refine .inl ⟨by omega, by omega, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · rw [eq]
        exact if_neg not1
      · exact safe _ mem
    · exact .inr ⟨split j :: pre,post,by rw [eq]; rfl,ok⟩

theorem Lazy_good (l : fib.Lazy z ms y) (g : Good z) : Good y := by
  induction l with
  | done => exact g
  | next e _ ih => exact ih e.after

theorem tail_legal (l : fib.Lazy z ms y) (h : fib.Best z (ms ++ ts)) : fib.Best y ts := by
  induction l with
  | done => exact h
  | next _ _ ih => exact ih h.tail

theorem safe_drop (l : fib.Legal z ms) (safe : ∀ a ∈ ms, fib.need a 1 = 0)
    (g : Good y) (eq : ∀ u, u ≠ 1 → y u = z u) : fib.Legal y ms := by
  induction ms generalizing y z with
  | nil => rw [Legal]; trivial
  | cons a ms ih =>
    rw [Legal] at l ⊢
    have en : fib.Enabled y a := by
      refine ⟨l.1.1, fun u => ?_⟩
      by_cases one : u = 1
      · rw [one, safe a (by simp)]
        exact g 1
      · rw [eq u one]
        exact l.1.2 u
    refine ⟨en, ih l.2 (fun t ht => safe t (by simp [ht])) en.after ?_⟩
    intro u hu
    unfold step
    rw [eq u hu]

def label (p : Nat) (ms : List Move) := ms.map (fun a => (p,a))

theorem recolor (s : Sound m x) (hp : p ≤ m) (hq : q ≤ m)
    (l : fib.Legal (x p) (ms ++ split 0 :: ts)) (safe : ∀ a ∈ ts, fib.need a 1 = 0) :
    Play m x (label p ms ++ (q,split 0) :: label p ts) := by
  induction ms generalizing x with
  | nil =>
    rw [List.nil_append, Legal] at l
    have e : Can m x (q,split 0) := by
      refine ⟨hq, can_split (x := x q) (s q hq).1 ?_⟩
      rw [(s q hq).2, ← (s p hp).2]
      exact l.1.high
    change Play m x ((q,split 0) :: label p ts)
    rw [Play]
    apply And.intro e
    apply one_branch _ hp
    refine safe_drop l.2 safe ((s.after e p hp).1) ?_
    intro u off
    unfold put
    split
    · rfl
    · next neg => simp [fib, step, change, give, need, off, show 0 ≠ u by grind]
  | cons a ms ih =>
    rw [List.cons_append, Legal] at l
    have e : Can m x (p,a) := ⟨hp,l.1⟩
    simp only [label, List.map_cons, List.cons_append, Play]
    refine ⟨e,ih (s.after e) ?_⟩
    rw [put_here]
    exact l.2

/-- The last unit move in the split phase can take any label when the
    lazy expansion starts with 0101. -/
theorem realize (l : fib.Lazy (start n) ms y) (pat : Pattern y)
    (hp : p ≤ m) (hq : q ≤ m) :
    ∃ pre post, Top m (seed n) (label p pre ++ (q,split 0) :: label p post) ∧
      pre ++ post ≠ [] := by
  have nz : n ≠ 0 := by
    intro zero
    subst n
    have calm : fib.Calm (start 0) := by
      intro u
      simp [fib,start,dot]
    have eq := (lazy_unique l (.done calm)).1
    have low := pat.2.1
    rw [eq] at low
    simp [dot,start] at low
  obtain ⟨bs, best⟩ := best_exists fib (start_budget n)
  obtain ⟨ws, _, opt, _⟩ := factor (start_budget n) l best
  have tail := cold_end (Lazy_good l (start_good _)) l.calm pat (tail_legal l opt)
  rcases mark l pat.1 pat.2.2.1 with ⟨zero,_⟩ | ⟨pre,post,eq,safe⟩
  · simp [start,dot,nz] at zero
  have rest : ∀ a ∈ post ++ ws, fib.need a 1 = 0 := by
    intro a ha
    rcases List.mem_append.mp ha with t | t
    · exact safe _ t
    · exact tail _ t
  rw [eq, List.append_assoc, List.cons_append] at opt
  refine ⟨pre,post ++ ws, optimum.mpr ⟨seed_sound _ _,
    recolor (seed_sound _ _) hp hq opt.1 rest, ?_⟩, ?_⟩
  · rw [flat_seed]
    simpa [label, List.map_map, Function.comp_def] using opt
  · intro bad
    simp only [List.append_eq_nil_iff] at bad
    rw [eq,bad.1,bad.2.1] at l
    cases l with
    | next e t =>
      cases t with
      | done =>
        have high := pat.2.2.2
        simp [step,change,fib,give,need,start,dot] at high

end Branches



namespace Branches
open Longest Longest.Rules Longest.Move

def Mixed (as : List Turn) := ∃ a ∈ as, ∃ t ∈ as, a.1 ≠ t.1

theorem mixed_iff {m n : Nat} {ms : List Move} {y : Board} (many : 1 ≤ m)
    (l : fib.Lazy (start n) ms y) :
    (∃ as, Top m (seed n) as ∧ Mixed as) ↔ Pattern y := by
  constructor
  · rintro ⟨as,top,a,ha,t,ht,ne⟩
    obtain ⟨p,_,mono | ⟨pat,_⟩⟩ := rigidity l top
    · exact False.elim (ne ((mono a ha).trans (mono t ht).symm))
    · exact pat
  · intro pat
    obtain ⟨pre,post,h,used⟩ := realize l pat (Nat.zero_le m) many
    refine ⟨_, h, (1,split 0), ?_, ?_⟩
    · simp
    · cases pre with
      | cons a as => exact ⟨(0,a), by simp [label], by simp⟩
      | nil =>
        cases post with
        | nil => exact False.elim (used rfl)
        | cons a as => exact ⟨(0,a), by simp [label], by simp⟩

def exampleBoard (a b c d : Int) : Board := fun u =>
  if u = 0 then a else if u = 1 then b else if u = 2 then c else if u = 3 then d else 0

theorem seven_lazy :
    fib.Lazy (start 7) ([0,0,0,1,0,1,2,0].map split) (exampleBoard 0 1 0 1) := by
  have z : start 7 = exampleBoard 7 0 0 0 := by
    funext u
    simp [start, dot, exampleBoard]
  rw [z]
  simp only [List.map_cons,List.map_nil]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 7 0 0 0) (split 0) = exampleBoard 5 1 0 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 5 1 0 0) (split 0) = exampleBoard 3 2 0 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 3 2 0 0) (split 0) = exampleBoard 1 3 0 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 1 3 0 0) (split 1) = exampleBoard 2 1 1 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 2 1 1 0) (split 0) = exampleBoard 0 2 1 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 0 2 1 0) (split 1) = exampleBoard 1 0 2 0 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 1 0 2 0) (split 2) = exampleBoard 2 0 0 1 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  refine .next (can_split (by intro u; unfold exampleBoard; grind) (by decide)) ?_
  have e : fib.step (exampleBoard 2 0 0 1) (split 0) = exampleBoard 0 1 0 1 := by
    funext u
    simp only [step, change, need, give, exampleBoard, fib]
    grind (splits := 18)
  rw [e]
  apply Lazy.done
  intro u
  simp only [exampleBoard, fib]
  grind

theorem seven : ∃ as, Top 1 (seed 7) as ∧ Mixed as :=
  (mixed_iff (by decide) seven_lazy).mpr (by unfold Pattern; decide)

end Branches
