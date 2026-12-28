import Proof
namespace LinkStones

/-- Independent pieces of the remaining pattern are a selective sum.
    A player may move in any nonempty collection of pieces at once. -/
def zone (p : Pattern) := p.1 ||| p.2
def merge (p q : Pattern) : Pattern := (p.1 ||| q.1,p.2 ||| q.2)

def Apart (p q : Pattern) :=
  zone p &&& zone q = 0 ∧ zone p &&& near q.1 = 0 ∧ zone q &&& near p.1 = 0

def Inside (p q : Pattern) := sub p.1 q.1 ∧ sub (zone p) (zone q)

def Neat (p : Pattern) := p.1 &&& near p.1 = p.1

theorem disjoint_bits (x y : Board) :
    x &&& y = 0 ↔ ∀ i, has x i → ¬has y i := by
  simp only [eqBoard,has_and,has_zero]
  grind

theorem Apart.at_cell {p q : Pattern} (h : Apart p q) (i : Square) :
    (has (zone p) i → ¬has (zone q) i) ∧
    (has (zone p) i → ¬has (near q.1) i) ∧
    (has (zone q) i → ¬has (near p.1) i) :=
  ⟨(disjoint_bits _ _).mp h.1 i, (disjoint_bits _ _).mp h.2.1 i,
    (disjoint_bits _ _).mp h.2.2 i⟩

theorem Apart.smaller {p q r s : Pattern} (h : Apart p q)
    (a : Inside r p) (b : Inside s q) : Apart r s := by
  simp only [Apart,disjoint_bits]
  refine ⟨fun i hi hj => (h.at_cell i).1 (a.2 _ hi) (b.2 _ hj),
    fun i hi hj => (h.at_cell i).2.1 (a.2 _ hi) (near_mono b.1 _ hj),
    fun i hi hj => (h.at_cell i).2.2 (b.2 _ hi) (near_mono a.1 _ hj)⟩

def advance (p : Pattern) (m : Board) : Pattern :=
  (remaining p.1 m,front p.1 p.2 m)

theorem inside_advance (p : Pattern) (m : Board) : Inside (advance p m) p := by
  simp only [Inside,sub,advance,zone,remaining,front,has_and,has_or]
  grind

theorem inside_next (p : Pattern) (m : Board) : Inside (nextShape p m) p := by
  simp only [Inside,sub,nextShape,trim,zone,remaining,front,has_and,has_or]
  grind

theorem neat_next (p : Pattern) (m : Board) : Neat (nextShape p m) := by
  have h (w : Board) : (w &&& near w) &&& near (w &&& near w) = (w &&& near w) := by
    apply extBoard
    intro i
    rw [has_and]
    refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
    obtain ⟨hw,hn⟩ := (has_and _ _ _).mp hi
    obtain ⟨j,hj,he⟩ := (has_near _ _).mp hn
    exact (has_near _ _).mpr ⟨j,(has_and _ _ _).mpr ⟨hj,cross hw he⟩,he⟩
  exact h _

theorem next_zero {p : Pattern} (h : Neat p) : nextShape p 0 = p := by
  have a : traps p.1 = 0 := by
    apply extBoard
    intro i
    have e := eqBoard.mp h i
    simp only [traps,has_and,has_not,has_zero] at e ⊢
    grind
  have hw : remaining p.1 0 = p.1 := by
    apply extBoard
    simp only [remaining,show near 0 = 0 by rfl,has_and,has_not,has_zero]
    grind
  have hb : front p.1 p.2 0 = p.2 := by
    apply extBoard
    simp only [front,show near 0 = 0 by rfl,has_or,has_and,has_not,has_zero]
    grind
  rw [nextShape,hw,hb,trim,a,h]
  apply Prod.ext
  · rfl
  · change p.2 &&& ~~~near 0 = p.2
    apply extBoard
    simp only [show near 0 = 0 by rfl,has_and,has_not,has_zero]
    grind

theorem advance_merge {p q : Pattern} {m n : Board} (hs : Apart p q)
    (hm : sub m p.2) (hn : sub n q.2) :
    advance (merge p q) (m ||| n) = merge (advance p m) (advance q n) := by
  have e : ∀ i, has p.1 i → ¬has (near n) i := by
    apply no_touch
    exact fun i hi => (hs.at_cell i).2.2 ((has_or _ _ _).mpr (.inr (hn i hi)))
  have f : ∀ i, has q.1 i → ¬has (near m) i := by
    apply no_touch
    exact fun i hi => (hs.at_cell i).2.1 ((has_or _ _ _).mpr (.inr (hm i hi)))
  apply Prod.ext <;> apply extBoard <;> intro i
  all_goals
    have ht := (hs.at_cell i).1
    specialize hm i
    specialize hn i
    specialize e i
    specialize f i
    simp only [advance,merge,remaining,front,zone,near_join,has_and,has_not,has_or] at ht ⊢
    grind

theorem finish_merge {p q : Pattern} (h : Apart p q) :
    free (p.1 ||| q.1) (p.2 ||| q.2) = free p.1 p.2 ||| free q.1 q.2 ∧
    trim (p.1 ||| q.1) (p.2 ||| q.2) = merge (trim p.1 p.2) (trim q.1 q.2) := by
  have ht : traps (p.1 ||| q.1) = traps p.1 ||| traps q.1 := by
    apply extBoard
    intro i
    have := h.at_cell i
    simp only [zone,traps,near_join,has_and,has_or,has_not] at this ⊢
    grind
  refine ⟨?_,Prod.ext ?_ ?_⟩
  · apply extBoard
    intro i
    have := h.at_cell i
    simp only [zone,free,near_join,has_and,has_or,has_not] at this ⊢
    grind
  · apply extBoard
    intro i
    have := h.at_cell i
    simp only [zone,trim,merge,near_join,has_and,has_or] at this ⊢
    grind
  · apply extBoard
    intro i
    have := h.at_cell i
    have sk (w : Board) : has (near (traps w)) i → has (near w) i :=
      near_mono (x := traps w) (fun _ hu => ((has_and _ _ _).mp hu).1) i
    have hp := sk p.1
    have hq := sk q.1
    simp only [zone,trim,merge,ht,near_join,has_and,has_or,has_not] at this ⊢
    grind

theorem step_merge {p q : Pattern} {m n : Board} (hs : Apart p q)
    (hm : sub m p.2) (hn : sub n q.2) :
    dropped (merge p q) (m ||| n) = dropped p m ||| dropped q n ∧
    nextShape (merge p q) (m ||| n) = merge (nextShape p m) (nextShape q n) := by
  let a := advance (merge p q) (m ||| n)
  change free a.1 a.2 = _ ∧ trim a.1 a.2 = _
  unfold a
  rw [advance_merge hs hm hn]
  exact finish_merge (hs.smaller (inside_advance _ _) (inside_advance _ _))

/-- On one component we can pass exactly when the opponent passed there. -/
theorem pass_reply {p : Pattern} (h : Ready p) (hn : Neat p) {m : Board}
    (hm : sub m p.2) (hd : dropped p m = 0) :
    ∃ r, (m ≠ 0 → r ≠ 0) ∧ sub r (nextShape p m).2 ∧
      dropped (nextShape p m) r = 0 ∧ Ready (nextShape (nextShape p m) r) := by
  by_cases he : m = 0
  · subst m
    refine ⟨0,fun a => a,?_,?_,?_⟩
    · intro i hi; exact (has_zero i hi).elim
    · rwa [next_zero hn]
    · rwa [next_zero hn,next_zero hn]
  obtain ⟨r,hr,hs,hf,hh⟩ := h.replies m he hm hd
  exact ⟨r,fun _ => hr,hs,hf,hh⟩

theorem empty_union (u v : Board) : u ||| v = 0 ↔ u = 0 ∧ v = 0 :=
  BitVec.or_eq_zero_iff

theorem ready_merge {p q : Pattern} (hp : Ready p) (hq : Ready q)
    (np : Neat p) (nq : Neat q) (hs : Apart p q) : Ready (merge p q) := by
  let together := fun z => ∃ a b, Ready a ∧ Ready b ∧ Neat a ∧ Neat b ∧
      Apart a b ∧ z = merge a b
  refine ⟨together,⟨p,q,hp,hq,np,nq,hs,rfl⟩,?_⟩
  rintro _ ⟨a,b,ha,hb,na,nb,sep,rfl⟩ m hm hsub hd
  let x := m &&& a.2
  let y := m &&& b.2
  have mx : sub x a.2 := fun _ h => ((has_and _ _ _).mp h).2
  have my : sub y b.2 := fun _ h => ((has_and _ _ _).mp h).2
  have split_m : m = x ||| y := by
    apply extBoard
    intro i
    specialize hsub i
    simp only [merge,x,y,has_and,has_or] at hsub ⊢
    grind
  obtain ⟨h1,h2⟩ := step_merge sep mx my
  rw [split_m,h1,empty_union] at hd
  obtain ⟨u,hu,mu,du,ru⟩ := pass_reply ha na mx hd.1
  obtain ⟨v,hv,mv,dv,rv⟩ := pass_reply hb nb my hd.2
  have sep' := sep.smaller (inside_next a x) (inside_next b y)
  obtain ⟨h3,h4⟩ := step_merge sep' mu mv
  rw [split_m,h2]
  refine ⟨u ||| v,?_,?_,?_,?_⟩
  · rw [ne_eq,empty_union]
    rw [split_m,ne_eq,empty_union] at hm
    grind
  · intro i
    specialize mu i
    specialize mv i
    simp only [merge,has_or]
    grind
  · rw [h3,du,dv]; rfl
  · rw [h4]
    exact ⟨_,_,ru,rv,neat_next _ _,neat_next _ _,
      sep'.smaller (inside_next _ _) (inside_next _ _),rfl⟩

end LinkStones
