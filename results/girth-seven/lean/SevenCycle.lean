import WellVECovered.GirthSeven

/-!
## Optimal independent isolating sets

We use the well-ve-covered definitions and the basic short-cycle and private
neighbor lemmas of Quintero. A dark vertex is outside the closed neighborhood.
The auxiliary objective minimizes the number of dark vertices.
-/

open SimpleGraph Finset WellVECovered
open scoped Classical
namespace SevenCycle

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {D S : Finset V} {a b c d e f g h i j p q r s t u v w x y z : V}

section

abbrev Dark (G : SimpleGraph V) (D : Finset V) (x : V) :=
  ¬ IsDominatedBy G D x

def Hot (G : SimpleGraph V) (D : Finset V) (x : V) :=
  ∃ z, Dark G D z ∧ G.Adj x z

noncomputable def fog (G : SimpleGraph V) (D : Finset V) : Finset V :=
  univ.filter (Dark G D)

@[simp] lemma mem_fog : x ∈ fog G D ↔ Dark G D x := by simp [fog]

structure Opt (G : SimpleGraph V) (D : Finset V) : Prop where
  girth : (7 : ℕ∞) ≤ G.egirth
  well : IsWellVECovered G
  mini : IsMinIndepVEDom G D
  best : ∀ S, IsIndepVEDom G S → S.card = D.card → (fog G D).card ≤ (fog G S).card

theorem exists_opt (hg : (7 : ℕ∞) ≤ G.egirth) (hw : IsWellVECovered G) :
    ∃ D, Opt G D := by
  obtain ⟨D₀, h₀⟩ := exists_isMinIndepVEDom G
  let C := (univ : Finset (Finset V)).filter (IsMinIndepVEDom G)
  have hm {S : Finset V} : S ∈ C ↔ IsMinIndepVEDom G S := by simp [C]
  obtain ⟨D, hD, hb⟩ := C.exists_min_image (fun S => (fog G S).card) ⟨D₀, hm.mpr h₀⟩
  refine ⟨D, hg, hw, hm.mp hD, ?_⟩
  intro S hs he
  exact hb S (hm.mpr (isMinIndepVEDom_of_card_eq hw (hm.mp hD) hs he))

lemma Opt.ind (o : Opt G D) : IsIndep G D := o.mini.1.1

lemma Opt.dark (o : Opt G D) (hx : Dark G D x) (hy : Dark G D y) :
    ¬ G.Adj x y := (isVEDominating_iff_indep_undom.mp o.mini.1.2) x y hx hy

lemma Opt.le (o : Opt G D) (hs : IsIndepVEDom G S) : D.card ≤ S.card :=
  card_le_of_isIndepVEDom o.well o.mini hs

lemma Opt.move (o : Opt G D) (hs : IsIndepVEDom G S) (he : S.card = D.card)
    (h : (fog G S).card ≤ (fog G D).card) : Opt G S := by
  refine ⟨o.girth, o.well, isMinIndepVEDom_of_card_eq o.well o.mini hs he, ?_⟩
  exact fun T ht hT => h.trans (o.best T ht (hT.trans he))

lemma Opt.exactFog (o : Opt G D) (hs : IsIndepVEDom G S) (he : S.card = D.card)
    {A : Finset V} (sub : fog G S ⊆ A) (bound : A.card ≤ (fog G D).card) :
    Opt G S ∧ fog G S = A := by
  exact ⟨o.move hs he ((card_le_card sub).trans bound),
    eq_of_subset_of_card_le sub (bound.trans (o.best S hs he))⟩

lemma dark_out (h : Dark G D x) : x ∉ D := fun e => h (.inl e)
lemma dark_far (h : Dark G D x) (ha : a ∈ D) : ¬ G.Adj a x :=
  fun e => h (.inr ⟨a, ha, e⟩)

lemma Opt.tri (o : Opt G D) (xy : G.Adj x y) (yz : G.Adj y z) :
    ¬ G.Adj z x := no_cycle3 (le_trans (by decide : (4 : ℕ∞) ≤ 7) o.girth) xy yz

lemma Opt.quad (o : Opt G D) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) : b = d := by
  by_contra h
  exact no_cycle4 (le_trans (by decide : (5 : ℕ∞) ≤ 7) o.girth) ab bc cd da ac h

/-- Even if some vertices repeat, a closed walk of length five is impossible. -/
lemma Opt.five (o : Opt G D) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) : False := by
  apply no_cycle5 (le_trans (by decide : (6 : ℕ∞) ≤ 7) o.girth) ab bc cd de ea
  · rintro rfl; exact o.tri cd de ea
  · rintro rfl; exact o.tri ab bc cd
  · rintro rfl; exact o.tri de ea ab
  · rintro rfl; exact o.tri bc cd de
  · rintro rfl; exact o.tri ea ab bc

lemma Opt.six (o : Opt G D) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) (fa : G.Adj f a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f) (ea : e ≠ a)
    (fb : f ≠ b) : False := by
  have ad : a ≠ d := by rintro rfl; exact o.tri ab bc cd
  have be : b ≠ e := by rintro rfl; exact o.tri bc cd de
  have cf : c ≠ f := by rintro rfl; exact o.tri cd de ef
  apply no_cycle6 o.girth ab bc cd de ef fa
  simp [ac, bd, ce, df, ea.symm, fb.symm, ad, be, cf, ab.ne, bc.ne, cd.ne, de.ne,
    ef.ne, fa.ne.symm]

/-- The only center adjacent to x is d. -/
structure Own (G : SimpleGraph V) (D : Finset V) (d x : V) : Prop where
  mem : d ∈ D
  adj : G.Adj d x
  only : ∀ {a}, a ∈ D → G.Adj a x → a = d

lemma Own.out (h : Own G D d x) (o : Opt G D) : x ∉ D :=
  fun e => o.ind d h.mem x e h.adj

lemma Own.toMem (h : Own G D d x) (o : Opt G D) : x ∈ privNbrs G D d := by
  refine mem_privNbrs_iff.mpr ⟨h.adj, h.out o, ?_⟩
  intro a ha e
  exact (mem_erase.mp ha).1 (h.only (mem_erase.mp ha).2 e)

lemma own_of_mem (hd : d ∈ D) (hx : x ∈ privNbrs G D d) : Own G D d x := by
  obtain ⟨h, -, h'⟩ := mem_privNbrs_iff.mp hx
  refine ⟨hd, h, fun {a} ha e => ?_⟩
  by_contra hn
  exact h' a (mem_erase.mpr ⟨hn, ha⟩) e

lemma Opt.own (o : Opt G D) (hd : d ∈ D) : ∃ x, Own G D d x := by
  obtain ⟨x, hx⟩ := (isMinIndepVEDom_iff_privNbrs o.mini.1).mp o.mini d hd
  exact ⟨x, own_of_mem hd hx⟩

lemma Own.unique (h : Own G D d x) (k : Own G D f x) : d = f :=
  k.only h.mem h.adj

lemma Own.ne (h : Own G D d x) (k : Own G D f y) (hn : d ≠ f) : x ≠ y := by
  rintro rfl
  exact hn (h.unique k)

lemma Own.noCross (h : Own G D d x) (hf : f ∈ D) (hn : f ≠ d) : ¬G.Adj f x :=
  fun e => hn (h.only hf e)

structure Solo (G : SimpleGraph V) (D : Finset V) (f t : V) : Prop where
  own : Own G D f t
  uniq : ∀ {x}, Own G D f x → x = t

structure Link (G : SimpleGraph V) (D : Finset V) (f v x : V) : Prop where
  left : f ∈ D
  right : v ∈ D
  ne : f ≠ v
  fst : G.Adj f x
  snd : G.Adj v x
  only : ∀ {a}, a ∈ D → G.Adj a x → a = f ∨ a = v

lemma Link.symm (l : Link G D f v x) : Link G D v f x :=
  ⟨l.right, l.left, l.ne.symm, l.snd, l.fst, fun ha h => (l.only ha h).symm⟩

lemma Link.unique (l : Link G D f v x) (o : Opt G D) (k : Link G D f v y) :
    x = y := o.quad l.fst l.snd.symm k.snd k.fst.symm l.ne

lemma Link.not_own (l : Link G D f v x) (k : Own G D d x) : False :=
  l.ne ((k.only l.left l.fst).trans (k.only l.right l.snd).symm)

lemma Link.dist (l : Link G D f v x) (k : Own G D d t) : x ≠ t := by
  rintro rfl
  exact l.not_own k

/-- A center with exactly two private neighbors and one specified contact. -/
structure Pair (G : SimpleGraph V) (D : Finset V) (d p q z : V) : Prop where
  a : Own G D d p
  b : Own G D d q
  ne : p ≠ q
  exacts : ∀ {x}, Own G D d x → x = p ∨ x = q
  dark : Dark G D z
  edge : G.Adj p z

lemma Pair.hot (k : Pair G D d p q z) : Hot G D p := ⟨z, k.dark, k.edge⟩

lemma Pair.mem (k : Pair G D d p q z) : d ∈ D := k.a.mem

lemma Pair.unique (k : Pair G D d p q z) (o : Opt G D)
    (k' : Pair G D d r s z) : p = r ∧ q = s := by
  have eq := o.quad k.a.adj k.edge k'.edge.symm k'.a.adj.symm
    (show d ≠ z from fun e => dark_out k.dark (e ▸ k.mem))
  subst r
  exact ⟨rfl, (k'.exacts k.b).resolve_left k.ne.symm⟩

end

/-! One-center replacements, minimality obstructions and the reversible singleton flip. -/

section

variable {B : Finset V}

def trade (D : Finset V) (d : V) (B : Finset V) := B ∪ D.erase d
abbrev shift (D : Finset V) (d t : V) := trade D d {t}

lemma mt : x ∈ trade D d B ↔ x ∈ B ∨ x ≠ d ∧ x ∈ D := by simp [trade]
lemma ms : x ∈ shift D d t ↔ x = t ∨ x ≠ d ∧ x ∈ D := by simp [shift, mt]

structure Change (G : SimpleGraph V) (D : Finset V) (d : V) (B : Finset V) : Prop where
  mem : d ∈ D
  ind : IsIndep G B
  free : ∀ b ∈ B, Dark G (D.erase d) b
  hit : IsDominatedBy G B d
  cover : ∀ {p}, Own G D d p → Hot G D p → IsDominatedBy G B p

lemma Own.free (h : Own G D d x) (o : Opt G D) : Dark G (D.erase d) x :=
  ((mem_privNbrs_iff_not_dom o.ind h.mem).mp (h.toMem o)).2

lemma dark_sub (hs : S ⊆ D) (hx : Dark G D x) : Dark G S x :=
  fun e => hx (isDominatedBy_mono hs e)

lemma Change.size (c : Change G D d B) :
    (trade D d B).card = B.card + (D.card - 1) := by
  have h : Disjoint B (D.erase d) := disjoint_left.mpr fun {x} b e => dark_out (c.free x b) e
  rw [trade, card_union_of_disjoint h, card_erase_of_mem c.mem]

lemma Change.same (c : Change G D d {t}) : (shift D d t).card = D.card := by
  have := card_pos.mpr (show D.Nonempty from ⟨d, c.mem⟩)
  rw [shift, c.size, card_singleton]
  omega

lemma Change.indep (c : Change G D d B) (o : Opt G D) : IsIndep G (trade D d B) := by
  intro x hx y hy e
  rcases mem_union.mp hx with b|m <;> rcases mem_union.mp hy with k|l
  · exact c.ind x b y k e
  · exact dark_far (c.free x b) l e.symm
  · exact dark_far (c.free y k) m e
  · exact o.ind x (mem_of_mem_erase m) y (mem_of_mem_erase l) e

lemma Change.lost (c : Change G D d B) (h : Dark G (trade D d B) x) :
    Dark G D x ∨ Own G D d x ∧ ¬Hot G D x := by
  have nb := dark_sub (subset_union_left : B ⊆ trade D d B) h
  have nd : x ≠ d := by rintro rfl; exact nb c.hit
  have nr := dark_sub (subset_union_right : D.erase d ⊆ trade D d B) h
  by_cases old : IsDominatedBy G D x
  · right
    have own : Own G D d x := by
      rcases old with m|⟨a, m, e⟩
      · exact (dark_out nr (mem_erase.mpr ⟨nd, m⟩)).elim
      have unique : ∀ {a}, a ∈ D → G.Adj a x → a = d := by
        intro u hu eu
        by_contra n
        exact dark_far nr (mem_erase.mpr ⟨n, hu⟩) eu
      exact ⟨c.mem, unique m e ▸ e, unique⟩
    exact ⟨own, fun t => nb (c.cover own t)⟩
  · exact .inl old

lemma Change.good (c : Change G D d B) (o : Opt G D) :
    IsIndepVEDom G (trade D d B) := by
  refine ⟨c.indep o, isVEDominating_iff_indep_undom.mpr ?_⟩
  intro x y hx hy e
  rcases c.lost hx with dx | ⟨px, fx⟩ <;> rcases c.lost hy with dy | ⟨py, fy⟩
  · exact o.dark dx dy e
  · exact fy ⟨x, dx, e.symm⟩
  · exact fx ⟨y, dy, e⟩
  · exact o.tri px.adj e py.adj.symm

/-- Some surviving center must lose its entire old private set. -/
lemma Change.blocked (c : Change G D d B) (o : Opt G D) (large : 2 ≤ B.card)
    (fresh : ∀ b ∈ B, ∃ x, Own G (trade D d B) b x) :
    ∃ f ∈ D, f ≠ d ∧ ∀ {x}, Own G D f x → ∃ b ∈ B, G.Adj b x := by
  by_contra h
  have all : IsMinIndepVEDom G (trade D d B) := by
    refine (isMinIndepVEDom_iff_privNbrs (c.good o)).mpr ?_
    intro f m
    have own : ∃ x, Own G (trade D d B) f x := by
      rcases mt.mp m with n|⟨n, hf⟩
      · exact fresh f n
      by_contra none
      apply h
      refine ⟨f, hf, n, ?_⟩
      intro x ox
      by_contra miss
      apply none
      refine ⟨x, m, ox.adj, ?_⟩
      intro a ha e
      rcases mt.mp ha with l|l
      · exact (miss ⟨a, l, e⟩).elim
      · exact ox.only l.2 e
    obtain ⟨x, ox⟩ := own
    exact ⟨x, mem_privNbrs_iff.mpr ⟨ox.adj, fun e => c.indep o f m x e ox.adj,
      fun a ha e => (mem_erase.mp ha).1 (ox.only (mem_erase.mp ha).2 e)⟩⟩
  have eq := o.well _ _ o.mini all
  rw [c.size] at eq
  omega

lemma changeOne (o : Opt G D) (h : Own G D d t)
    (hit : ∀ {x}, Own G D d x → Hot G D x → x = t) :
    Change G D d {t} := by
  refine ⟨h.mem, ?_, ?_, .inr ⟨t, mem_singleton_self _, h.adj.symm⟩, ?_⟩
  · intro a ha b hb
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
    exact fun e => e.ne rfl
  · intro a ha
    rw [mem_singleton.mp ha]
    exact h.free o
  · intro x hx hot
    exact .inl (mem_singleton.mpr (hit hx hot))

lemma Own.former (h : Own G D d t) (o : Opt G D) :
    Own G (shift D d t) t d := by
  refine ⟨ms.mpr (.inl rfl), h.adj.symm, ?_⟩
  intro a ha e
  rcases ms.mp ha with rfl|k
  · rfl
  · exact (o.ind a k.2 d h.mem e).elim

lemma Own.origin (ht : Own G D d t) (o : Opt G D)
    (k : Own G (shift D d t) t x) : x = d ∨ Dark G D x := by
  by_cases n : x = d
  · exact .inl n
  right
  rintro (m|⟨a,m,e⟩)
  · exact n (ht.only m k.adj.symm)
  by_cases ad : a = d
  · subst a
    exact o.tri ht.adj k.adj e.symm
  have at' := k.only (ms.mpr (.inr ⟨ad,m⟩)) e
  exact ht.out o (at' ▸ m)

lemma Solo.flip (h : Solo G D f t) (o : Opt G D) :
    Opt G (shift D f t) ∧ fog G (shift D f t) = fog G D ∧ Solo G (shift D f t) t f := by
  have c := changeOne o h.own (fun hx _ => h.uniq hx)
  have sub : fog G (shift D f t) ⊆ fog G D := by
    intro x hx
    have dx := mem_fog.mp hx
    rcases c.lost dx with k|⟨p,-⟩
    · exact mem_fog.mpr k
    · exact (dark_out dx (ms.mpr (.inl (h.uniq p)))).elim
  obtain ⟨o', he⟩ := o.exactFog (c.good o) c.same sub (le_refl _)
  refine ⟨o', he, h.own.former o, ?_⟩
  intro x k
  rcases h.own.origin o k with eq|dx
  · exact eq
  have dx' := mem_fog.mp (show x ∈ fog G (shift D f t) by rw [he]; exact mem_fog.mpr dx)
  exact (dark_far dx' k.mem k.adj).elim

lemma Solo.cold (h : Solo G D f t) (o : Opt G D) : ¬Hot G D t := by
  rintro ⟨z,hz,e⟩
  have he := (h.flip o).2.1
  have dz := mem_fog.mp (show z ∈ fog G (shift D f t) by rw [he]; exact mem_fog.mpr hz)
  exact dark_far dz (ms.mpr (.inl rfl)) e

lemma hot_eq (he : fog G D = fog G S) : Hot G D x ↔ Hot G S x := by
  simp only [Hot, ← mem_fog, he]

lemma Own.survives (h : Own G D d x) (n : d ≠ f) (e : ¬G.Adj t x) :
    Own G (shift D f t) d x := by
  refine ⟨ms.mpr (.inr ⟨n,h.mem⟩), h.adj, ?_⟩
  intro a ha ea
  rcases ms.mp ha with rfl|m
  · exact (e ea).elim
  · exact h.only m.2 ea

lemma Own.lossOrGain (k : Own G (shift D f t) d x) (hd : d ∈ D) (n : d ≠ f)
    (hf : f ∈ D) : Own G D d x ∨ Link G D d f x := by
  have alt : ∀ {a}, a ∈ D → G.Adj a x → a = d ∨ a = f := by
    intro a ha e
    by_cases h : a = f
    · exact .inr h
    exact .inl (k.only (ms.mpr (.inr ⟨h,ha⟩)) e)
  by_cases e : G.Adj f x
  · exact .inr ⟨hd, hf, n, k.adj, e, alt⟩
  · exact .inl ⟨hd, k.adj, fun ha ea => (alt ha ea).resolve_right (by rintro rfl; exact e ea)⟩

/-- If a singleton's private vertex touches a private vertex of d,
the latter becomes a link, and no other change occurs at d. -/
lemma Solo.cut (h : Solo G D f t) (o : Opt G D) (k : Own G D d q)
    (e : G.Adj t q) :
    Link G (shift D f t) t d q ∧
    ∀ {x}, Own G (shift D f t) d x ↔ Own G D d x ∧ x ≠ q := by
  have n : d ≠ f := by rintro rfl; exact o.tri h.own.adj e k.adj.symm
  have nd : t ≠ d := by rintro rfl; exact h.own.out o k.mem
  refine ⟨⟨ms.mpr (.inl rfl), ms.mpr (.inr ⟨n,k.mem⟩), nd, e, k.adj, ?_⟩, ?_⟩
  · intro a ha ea
    rcases ms.mp ha with h'|m
    · exact .inl h'
    · exact .inr (k.only m.2 ea)
  · intro x
    constructor
    · intro p
      have nx : x ≠ q := by
        rintro rfl
        exact nd (p.only (ms.mpr (.inl rfl)) e)
      refine ⟨?_,nx⟩
      rcases p.lossOrGain k.mem n h.own.mem with m|m
      · exact m
      · exact (o.five h.own.adj e k.adj.symm m.fst m.snd.symm).elim
    · rintro ⟨p,nx⟩
      exact p.survives n (fun et => nx (o.quad p.adj et.symm e k.adj.symm nd.symm))

end

/-! Exchanges forcing a singleton obstruction or a second pair center. -/

section

def Block (G : SimpleGraph V) (D : Finset V) (q : V) :=
  ∃ f t, Solo G D f t ∧ G.Adj t q

/-- Two active private neighbors force a singleton at some active neighbor. -/
lemma multi (o : Opt G D) (a : Own G D d p) (b : Own G D d q)
    (ne : p ≠ q) (hp : Hot G D p) (hq : Hot G D q) :
    ∃ x, Own G D d x ∧ Hot G D x ∧ Block G D x := by
  let B := univ.filter (fun x => Own G D d x ∧ Hot G D x)
  have mb {x} : x ∈ B ↔ Own G D d x ∧ Hot G D x := by simp [B]
  have bp := mb.mpr ⟨a,hp⟩
  have ch : Change G D d B := by
    refine ⟨a.mem, ?_, ?_, .inr ⟨p,bp,a.adj.symm⟩, ?_⟩
    · intro x hx y hy e
      exact o.tri (mb.mp hx).1.adj e (mb.mp hy).1.adj.symm
    · intro x hx
      exact (mb.mp hx).1.free o
    · intro x hx ht
      exact .inl (mb.mpr ⟨hx,ht⟩)
  have big : 2 ≤ B.card := by
    have sub : ({p,q} : Finset V) ⊆ B := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact bp
      · exact mb.mpr ⟨b,hq⟩
    simpa [ne] using card_le_card sub
  have fresh : ∀ x ∈ B, ∃ y, Own G (trade D d B) x y := by
    intro x hx
    obtain ⟨ox,z,hz,ex⟩ := mb.mp hx
    refine ⟨z, mt.mpr (.inl hx), ex, ?_⟩
    intro y hy e
    rcases mt.mp hy with m|m
    · exact o.quad (mb.mp m).1.adj e ex.symm ox.adj.symm
        (fun eq => dark_out hz (eq ▸ a.mem))
    · exact (dark_far hz m.2 e).elim
  obtain ⟨f,hf,n,lost⟩ := ch.blocked o big fresh
  obtain ⟨t,ht⟩ := o.own hf
  obtain ⟨x,hx,e⟩ := lost ht
  obtain ⟨ox,hot⟩ := mb.mp hx
  refine ⟨x,ox,hot,f,t,⟨ht,?_⟩,e.symm⟩
  intro u hu
  obtain ⟨y,hy,ey⟩ := lost hu
  have oy := (mb.mp hy).1
  have xf : x ≠ f := by rintro rfl; exact ox.out o hf
  by_cases eq : y = x
  · subst y
    exact o.quad hu.adj ey.symm e ht.adj.symm xf.symm
  by_contra ut
  exact o.six hu.adj ey.symm oy.adj.symm ox.adj e ht.adj.symm
    (by rintro rfl; exact oy.out o hf) (by rintro rfl; exact hu.out o a.mem)
    eq (by rintro rfl; exact ht.out o a.mem) xf (Ne.symm ut)

lemma Pair.noBlock (k : Pair G D d p q z) (o : Opt G D) : ¬Block G D q := by
  rintro ⟨f,t,h,e⟩
  obtain ⟨o',he,-⟩ := h.flip o
  obtain ⟨-,cut⟩ := h.cut o k.b e
  have one : Solo G (shift D f t) d p :=
    ⟨cut.mpr ⟨k.a,k.ne⟩, fun ha => (k.exacts (cut.mp ha).1).resolve_right (cut.mp ha).2⟩
  exact one.cold o' ((hot_eq he).mpr k.hot)

lemma Pair.cold (k : Pair G D d p q z) (o : Opt G D) : ¬Hot G D q := by
  intro hot
  obtain ⟨x,ox,-,block⟩ := multi o k.a k.b k.ne k.hot hot
  rcases k.exacts ox with rfl|rfl
  · obtain ⟨u,hu,eu⟩ := hot
    have rev : Pair G D d q x u := ⟨k.b,k.a,k.ne.symm, fun h => (k.exacts h).symm,hu,eu⟩
    exact rev.noBlock o block
  · exact k.noBlock o block

/-- Replace d by z and q. The single active private neighbor p touches z. -/
lemma exchange (o : Opt G D) (a : Own G D d p) (b : Own G D d q)
    (ne : p ≠ q) (hz : Dark G D z) (e : G.Adj p z)
    (only : ∀ {x}, Own G D d x → Hot G D x → x = p) :
    Block G D q ∨ ∃ w r s, Pair G D w r s z ∧ G.Adj s q := by
  let B : Finset V := {z,q}
  have mz : z ∈ B := by simp [B]
  have mq : q ∈ B := by simp [B]
  have dn : d ≠ z := fun h => dark_out hz (h ▸ a.mem)
  have nq : z ≠ q := by rintro rfl; exact dark_far hz b.mem b.adj
  have far : ¬G.Adj z q := fun eq => ne (o.quad a.adj e eq b.adj.symm dn)
  have ch : Change G D d B := by
    refine ⟨a.mem, ?_, ?_, .inr ⟨q,mq,b.adj.symm⟩, ?_⟩
    · intro x hx y hy ed
      simp only [B, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact ed.ne rfl
      · exact far ed
      · exact far ed.symm
      · exact ed.ne rfl
    · intro x hx
      simp only [B, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact dark_sub (erase_subset _ _) hz
      · exact b.free o
    · intro x hx ht
      rw [only hx ht]
      exact .inr ⟨z,mz,e.symm⟩
  have fresh : ∀ x ∈ B, ∃ y, Own G (trade D d B) x y := by
    intro x hx
    simp only [B, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · refine ⟨p, mt.mpr (.inl mz), e.symm, ?_⟩
      intro y hy ey
      rcases mt.mp hy with hy'|m
      · simp only [B, mem_insert, mem_singleton] at hy'
        rcases hy' with rfl|rfl
        · rfl
        · exact (o.tri b.adj ey a.adj.symm).elim
      · exact (m.1 (a.only m.2 ey)).elim
    · refine ⟨d, mt.mpr (.inl mq), b.adj.symm, ?_⟩
      intro y hy ey
      rcases mt.mp hy with hy'|m
      · simp only [B, mem_insert, mem_singleton] at hy'
        rcases hy' with rfl|rfl
        · exact (dark_far hz a.mem ey.symm).elim
        · rfl
      · exact (o.ind y m.2 d a.mem ey).elim
  obtain ⟨w,hw,n,lost⟩ := ch.blocked o (by simp [B,nq]) fresh
  have split : ∀ {x}, Own G D w x → G.Adj x z ∨ G.Adj x q := by
    intro x hx
    obtain ⟨u,hu,eu⟩ := lost hx
    simp only [B, mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact .inl eu.symm
    · exact .inr eu.symm
  have uz : ∀ {x y}, Own G D w x → G.Adj x z → Own G D w y → G.Adj y z → x = y :=
    fun a' e' b' f' => o.quad a'.adj e' f'.symm b'.adj.symm
      (by rintro rfl; exact dark_out hz hw)
  have uq : ∀ {x y}, Own G D w x → G.Adj x q → Own G D w y → G.Adj y q → x = y :=
    fun a' e' b' f' => o.quad a'.adj e' f'.symm b'.adj.symm
      (by rintro rfl; exact b.out o hw)
  obtain ⟨s,os,es⟩ : ∃ s, Own G D w s ∧ G.Adj s q := by
    by_contra none
    have every : ∀ {x}, Own G D w x → G.Adj x z :=
      fun {x} h => (split h).resolve_right (fun m => none ⟨x,h,m⟩)
    obtain ⟨r,or'⟩ := o.own hw
    have one : Solo G D w r := ⟨or',fun h => uz h (every h) or' (every or')⟩
    exact one.cold o ⟨z,hz,every or'⟩
  by_cases one : Solo G D w s
  · exact .inl ⟨w,s,one,es⟩
  obtain ⟨r,hr,rs⟩ : ∃ r, Own G D w r ∧ r ≠ s := by
    by_contra none
    exact one ⟨os, fun {r} h => by by_contra e'; exact none ⟨r,h,e'⟩⟩
  have er := (split hr).resolve_right (fun m => rs (uq hr m os es))
  refine .inr ⟨w,r,s,⟨hr,os,rs,?_,hz,er⟩,es⟩
  intro x h
  exact (split h).imp (fun m => uz h m hr er) (fun m => uq h m os es)

lemma Pair.partner (k : Pair G D d p q z) (o : Opt G D) :
    ∃ w r s, Pair G D w r s z ∧ G.Adj s q :=
  (exchange o k.a k.b k.ne k.dark k.edge
    (fun h ht => (k.exacts h).resolve_right (by rintro rfl; exact k.cold o ht))).resolve_left
      (k.noBlock o)

end

/-! All pair centers over the same dark vertex form a single matched pair. -/

section

lemma Pair.apart (k : Pair G D v p q z) (l : Pair G D w r s z) (o : Opt G D)
    (vw : v ≠ w) (vx : G.Adj v x) (wx : G.Adj w x) : False := by
  have xp : x ≠ p := by rintro rfl; exact vw (k.a.only l.mem wx).symm
  have xr : x ≠ r := by rintro rfl; exact vw (l.a.only k.mem vx)
  exact o.six vx wx.symm l.a.adj l.edge k.edge.symm k.a.adj.symm vw xr
    (by rintro rfl; exact dark_out l.dark l.mem) (l.a.ne k.a vw.symm)
    (by rintro rfl; exact dark_out k.dark k.mem) xp.symm

lemma Pair.diff (k : Pair G D v p q z) (l : Pair G D w r s z) (o : Opt G D)
    (edge : G.Adj q s) : v ≠ w := by
  rintro rfl
  exact o.tri k.b.adj edge l.b.adj.symm

/-- If the inactive neighbors of the centers in A can be dominated
by a subset B of those neighbors, we can replace A by B and z. -/
lemma protect (o : Opt G D) (hz : Dark G D z) {A B : Finset V}
    (removed : ∀ a ∈ A, ∃ p q, Pair G D a p q z ∧ IsDominatedBy G B q)
    (added : ∀ b ∈ B, ∃ a ∈ A, ∃ p, Pair G D a p b z)
    (ind : IsIndep G B) : A.card ≤ B.card + 1 := by
  let S := insert z (B ∪ (D \ A))
  have test {x} : x ∈ S ↔ x = z ∨ x ∈ B ∨ x ∈ D ∧ x ∉ A := by simp [S]
  have sub : A ⊆ D := by
    intro a ha
    obtain ⟨_,_,k,_⟩ := removed a ha
    exact k.mem
  have safe : ∀ b ∈ B, ¬G.Adj b z ∧ ∀ a ∈ D, a ∉ A → ¬G.Adj a b := by
    intro b hb
    obtain ⟨a,ha,p,k⟩ := added b hb
    refine ⟨fun e => k.cold o ⟨z,hz,e⟩, ?_⟩
    intro x hx nx e
    exact nx (k.b.only hx e ▸ ha)
  have indep : IsIndep G S := by
    intro x hx y hy e
    rcases test.mp hx with rfl|b|⟨m,n⟩ <;> rcases test.mp hy with rfl|c|⟨l,t⟩
    · exact e.ne rfl
    · exact (safe _ c).1 e.symm
    · exact dark_far hz l e.symm
    · exact (safe _ b).1 e
    · exact ind _ b _ c e
    · exact (safe _ b).2 _ l t e.symm
    · exact dark_far hz m e
    · exact (safe _ c).2 _ m n e
    · exact o.ind _ m _ l e
  have lost : ∀ {x}, Dark G S x → Dark G D x ∨ x ∈ D := by
    intro x hx
    by_cases dom : IsDominatedBy G D x
    · right
      rcases dom with hx' | ⟨d,hd,ed⟩
      · exact hx'
      have rem : ∀ {a}, a ∈ D → G.Adj a x → a ∈ A := by
        intro a ha ea
        by_contra na
        exact dark_far hx (test.mpr (.inr (.inr ⟨ha,na⟩))) ea
      obtain ⟨p,q,k,hq⟩ := removed d (rem hd ed)
      have own : Own G D d x := by
        refine ⟨hd, ed, ?_⟩
        intro a ha ea
        by_contra nd
        obtain ⟨_,_,l,_⟩ := removed a (rem ha ea)
        exact l.apart k o nd ea ed
      rcases k.exacts own with eq|eq
      · subst x
        exact (dark_far hx (test.mpr (.inl rfl)) k.edge.symm).elim
      · subst x
        exact (hx (isDominatedBy_mono (fun {_} m => test.mpr (.inr (.inl m))) hq)).elim
    · exact .inl dom
  have ok : IsIndepVEDom G S := by
    refine ⟨indep,isVEDominating_iff_indep_undom.mpr ?_⟩
    intro x y dx dy e
    rcases lost dx with l|l <;> rcases lost dy with r|r
    · exact o.dark l r e
    · exact dark_far l r e.symm
    · exact dark_far r l e
    · exact o.ind _ l _ r e
  have sz : S.card ≤ (B ∪ (D \ A)).card + 1 := card_insert_le _ _
  have su := card_union_le B (D \ A)
  have sd := card_sdiff_add_card_eq_card sub
  have := o.le ok
  omega

/-- Two edges at the same inactive private neighbor would save a center. -/
lemma noFork (o : Opt G D) (k : Pair G D v p q z)
    (l : Pair G D w r s z) (m : Pair G D d a b z)
    (e : G.Adj q s) (e' : G.Adj q b) : w = d := by
  have vw := k.diff l o e
  have vd := k.diff m o e'
  by_contra wd
  have h := protect o k.dark (A := {v,w,d}) (B := {q}) (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,_,k,.inl (mem_singleton_self _)⟩
    · exact ⟨_,_,l,.inr ⟨_,mem_singleton_self _,e⟩⟩
    · exact ⟨_,_,m,.inr ⟨_,mem_singleton_self _,e'⟩⟩)
    (by
      intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨v,by simp,_,k⟩)
    (by
      intro x hx y hy e
      exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  simp [vw,vd,wd] at h

lemma noDouble (o : Opt G D) (k : Pair G D v p q z)
    (l : Pair G D w r s z) (m : Pair G D d a b z) (n : Pair G D f t u z)
    (e : G.Adj q s) (e' : G.Adj b u)
    (vd : v ≠ d) (vf : v ≠ f) (wd : w ≠ d) (wf : w ≠ f) : False := by
  have vw := k.diff l o e
  have df := m.diff n o e'
  have far : ¬G.Adj q b := fun edge => wd (noFork o k l m e edge)
  have h := protect o k.dark (A := {v,w,d,f}) (B := {q,b}) (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,_,k,.inl (by simp)⟩
    · exact ⟨_,_,l,.inr ⟨q, by simp, e⟩⟩
    · exact ⟨_,_,m,.inl (by simp)⟩
    · exact ⟨_,_,n,.inr ⟨b, by simp, e'⟩⟩)
    (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ⟨_,by simp,_,k⟩
      · exact ⟨_,by simp,_,m⟩)
    (by
      intro x hx y hy edge
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact edge.ne rfl
      · exact far edge
      · exact far edge.symm
      · exact edge.ne rfl)
  simp [vw,vd,vf,wd,wf,df,k.b.ne m.b vd] at h

structure Ring7 (G : SimpleGraph V) (D : Finset V) (z p v q s w r : V) : Prop where
  left : Pair G D v p q z
  right : Pair G D w r s z
  join : G.Adj q s

lemma Ring7.rev (c : Ring7 G D z p v q s w r) : Ring7 G D z r w s q v p :=
  ⟨c.right,c.left,c.join.symm⟩

lemma Ring7.ne (c : Ring7 G D z p v q s w r) (o : Opt G D) : v ≠ w :=
  c.left.diff c.right o c.join

lemma Pair.ring (k : Pair G D v p q z) (o : Opt G D) :
    ∃ s w r, Ring7 G D z p v q s w r := by
  obtain ⟨w,r,s,l,e⟩ := k.partner o
  exact ⟨s,w,r,k,l,e.symm⟩

lemma Ring7.only (c : Ring7 G D z p v q s w r) (o : Opt G D)
    (m : Pair G D d a b z) : d = v ∨ d = w := by
  obtain ⟨u,f,t,n⟩ := m.ring o
  by_cases vd : v = d
  · exact .inl vd.symm
  by_cases wd : w = d
  · exact .inr wd.symm
  have vf : v ≠ f := by
    rintro rfl
    have hb := (c.left.unique o n.right).2
    exact wd (noFork o c.left c.right m c.join (hb.symm ▸ n.join.symm))
  have wf : w ≠ f := by
    rintro rfl
    have hb := (c.right.unique o n.right).2
    exact vd (noFork o c.right c.left m c.join.symm (hb.symm ▸ n.join.symm))
  exact (noDouble o c.left c.right m n.right c.join n.join vd vf wd wf).elim

lemma Pair.joined (k : Pair G D v p q z) (l : Pair G D w r s z) (o : Opt G D)
    (ne : v ≠ w) : G.Adj q s := by
  obtain ⟨b,d,a,c⟩ := k.ring o
  obtain rfl := (c.only o l).resolve_left ne.symm
  exact (c.right.unique o l).2 ▸ c.join

end

/-! One move on the seven-cycle, then the rotation exposing an old center. -/

section

lemma Pair.step (k : Pair G D v p q z) (o : Opt G D) :
    Opt G (shift D v p) ∧
    (∀ {x}, Dark G (shift D v p) x ↔ x = q ∨ x ≠ z ∧ Dark G D x) ∧
    Pair G (shift D v p) p v z q := by
  have ch := changeOne o k.a (fun h ht =>
    (k.exacts h).resolve_right (by rintro rfl; exact k.cold o ht))
  have sub : fog G (shift D v p) ⊆ insert q ((fog G D).erase z) := by
    intro x hx
    have dx := mem_fog.mp hx
    rcases ch.lost dx with dz|⟨h,_⟩
    · have n : x ≠ z := by
        rintro rfl
        exact dark_far dx (ms.mpr (.inl rfl)) k.edge
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨n,mem_fog.mpr dz⟩))
    · have eq := (k.exacts h).resolve_left (fun e => dark_out dx (ms.mpr (.inl e)))
      exact mem_insert.mpr (.inl eq)
  have zf := mem_fog.mpr k.dark
  have bd := card_insert_le q ((fog G D).erase z)
  rw [card_erase_add_one zf] at bd
  obtain ⟨o',eq⟩ := o.exactFog (ch.good o) ch.same sub bd
  have dark : ∀ {x}, Dark G (shift D v p) x ↔ x = q ∨ x ≠ z ∧ Dark G D x := by
    intro x
    rw [← mem_fog, eq, mem_insert, mem_erase, mem_fog]
  have nz : v ≠ z := fun e => dark_out k.dark (e ▸ k.mem)
  refine ⟨o', dark, k.a.former o, ⟨ms.mpr (.inl rfl), k.edge, ?_⟩, nz,
    ?_, dark.mpr (.inl rfl), k.b.adj⟩
  · intro a ha e
    exact (ms.mp ha).resolve_right (fun h => dark_far k.dark h.2 e)
  · intro x hx
    rcases k.a.origin o hx with h|h
    · exact .inl h
    right
    by_contra ne
    exact dark_far (dark.mpr (.inr ⟨ne,h⟩)) hx.mem hx.adj

lemma Pair.contact (k : Pair G D v p q z) (o : Opt G D) (d : Dark G D x)
    (e : G.Adj p x) : x = z := by
  obtain ⟨_,h,m⟩ := k.step o
  by_contra ne
  exact dark_far (h.mpr (.inr ⟨ne,d⟩)) m.mem e

lemma Ring7.step (c : Ring7 G D z p v q s w r) (o : Opt G D) :
    Opt G (shift D v p) ∧ Ring7 G (shift D v p) q v p z r w s := by
  obtain ⟨o',-,k⟩ := c.left.step o
  have n := (c.ne o).symm
  have nw : v ≠ s := by rintro rfl; exact c.right.b.out o c.left.mem
  have ps : ¬G.Adj p s := fun h => c.left.ne
    (o.quad c.left.a.adj h c.join.symm c.left.b.adj.symm nw)
  have pr : ¬G.Adj p r := o.tri c.right.edge c.left.edge.symm
  refine ⟨o',k,⟨c.right.b.survives n ps, c.right.a.survives n pr, c.right.ne.symm,
    ?_,k.dark,c.join.symm⟩,c.right.edge.symm⟩
  intro x hx
  rcases hx.lossOrGain c.right.mem n c.left.mem with h|h
  · exact (c.right.exacts h).symm
  · exact (c.left.apart c.right o (c.ne o) h.snd h.fst).elim

def turn (D : Finset V) (v w z s : V) : Finset V :=
  insert z (insert s ((D.erase v).erase w))

lemma tr : x ∈ turn D v w z s ↔ x = z ∨ x = s ∨ x ≠ w ∧ x ≠ v ∧ x ∈ D := by
  simp [turn]

lemma stays (h : f ∈ D) (n : f ≠ v) (m : f ≠ w) : f ∈ turn D v w z s :=
  tr.mpr (.inr (.inr ⟨m,n,h⟩))

/-- Three one-center moves expose v and put the centers at z and s. -/
lemma Ring7.rotate (c : Ring7 G D z p v q s w r) (o : Opt G D) :
    Opt G (turn D v w z s) ∧ Ring7 G (turn D v w z s) v p z r w s q ∧
    ∀ {x}, Dark G (turn D v w z s) x ↔ x = v ∨ x ≠ z ∧ Dark G D x := by
  obtain ⟨o1,c1⟩ := c.step o
  obtain ⟨o2,c2⟩ := c1.rev.step o1
  obtain ⟨o3,c3⟩ := c2.rev.step o2
  have hs : p ≠ s := c.left.a.ne c.right.b (c.ne o)
  have hp := c.left.a.out o
  have hset : turn D v w z s = shift (shift (shift D v p) w s) p z := by
    ext x
    simp only [tr, ms]
    grind
  rw [hset]
  refine ⟨o3,c3,?_⟩
  intro x
  rw [(c2.rev.left.step o2).2.1, (c1.rev.left.step o1).2.1, (c.left.step o).2.1]
  have nq : ¬Dark G D q := fun h => dark_far h c.left.mem c.left.b.adj
  have nr : ¬Dark G D r := fun h => dark_far h c.right.mem c.right.a.adj
  grind

lemma Ring7.back (c : Ring7 G D z p v q s w r) (o : Opt G D) :
    turn (turn D v w z s) z s v w = D := by
  ext x
  have zv := dark_out c.left.dark
  have sv := c.right.b.out o
  have h := c.left.mem
  have j := c.right.mem
  simp only [tr]
  grind

end

/-! A singleton linked to one center is also linked to its partner. -/

section

lemma Link.noncenter (l : Link G D f v x) (o : Opt G D) : x ∉ D :=
  fun m => o.ind f l.left x m l.fst

lemma Link.other (l : Link G D f v x) (o : Opt G D) (c : Ring7 G D z p v q s w r) :
    f ≠ w := by
  rintro rfl
  exact c.left.apart c.right o (c.ne o) l.snd l.fst

lemma Link.far (l : Link G D f v x) (o : Opt G D) (a : Own G D v p)
    (e : G.Adj p z) (nz : v ≠ z) : ¬G.Adj z x :=
  fun h => l.dist a (o.quad l.snd h.symm e.symm a.adj.symm nz)

lemma Link.farSolo (l : Link G D f v x) (o : Opt G D) (a : Own G D v p)
    (e : G.Adj p z) (nz : v ≠ z) (fz : f ≠ z) (k : Own G D f t) :
    ¬G.Adj z t := by
  intro h
  exact o.six k.adj.symm l.fst l.snd.symm a.adj e h
    (l.dist k).symm l.ne (l.dist a) nz (a.ne k l.ne.symm) fz.symm

lemma Ring7.changed (c : Ring7 G D z p v q s w r) (o : Opt G D) (m : f ∈ D)
    (n : f ≠ v) (nw : f ≠ w) (k : Own G (turn D v w z s) f x) :
    Own G D f x ∨ Link G D f v x ∨ Link G D f w x := by
  have both : ¬(G.Adj v x ∧ G.Adj w x) := fun h =>
    c.left.apart c.right o (c.ne o) h.1 h.2
  have keep : ∀ {a}, a ∈ D → G.Adj a x → a ≠ v → a ≠ w → a = f :=
    fun ha e av aw => k.only (stays ha av aw) e
  by_cases vx : G.Adj v x
  · refine .inr (.inl ⟨m,c.left.mem,n,k.adj,vx,?_⟩)
    intro a ha h
    by_cases av : a = v
    · exact .inr av
    exact .inl (keep ha h av (by rintro rfl; exact both ⟨vx,h⟩))
  by_cases wx : G.Adj w x
  · refine .inr (.inr ⟨m,c.right.mem,nw,k.adj,wx,?_⟩)
    intro a ha h
    by_cases aw : a = w
    · exact .inr aw
    exact .inl (keep ha h (by rintro rfl; exact vx h) aw)
  exact .inl ⟨m,k.adj,fun ha e => keep ha e (by rintro rfl; exact vx e)
    (by rintro rfl; exact wx e)⟩

lemma Ring7.became (c : Ring7 G D z p v q s w r)
    (m : f ∈ D) (n : f ≠ v) (nw : f ≠ w) (e : G.Adj f x)
    (ez : ¬G.Adj z x) (es : ¬G.Adj s x)
    (old : ∀ {a}, a ∈ D → G.Adj a x → a = f ∨ a = v ∨ a = w) :
    Own G (turn D v w z s) f x := by
  refine ⟨stays m n nw,e,?_⟩
  intro a ha ea
  rcases tr.mp ha with rfl|rfl|⟨aw,av,ad⟩
  · exact (ez ea).elim
  · exact (es ea).elim
  · exact (old ad ea).resolve_right (fun h => h.elim av aw)

lemma Ring7.leftOwn (c : Ring7 G D z p v q s w r) (o : Opt G D)
    (l : Link G D f v x) : Own G (turn D v w z s) f x := by
  have vz : v ≠ z := by rintro rfl; exact dark_out c.left.dark l.right
  have vs : v ≠ s := by rintro rfl; exact c.right.b.out o l.right
  exact c.became l.left l.ne (l.other o c) l.fst
    (l.far o c.left.a c.left.edge vz) (l.far o c.left.b c.join vs)
    (fun h e => (l.only h e).imp_right Or.inl)

lemma Ring7.rightOwn (c : Ring7 G D z p v q s w r) (o : Opt G D)
    (l : Link G D f w y) : Own G (turn D v w z s) f y := by
  have wz : w ≠ z := by rintro rfl; exact dark_out c.right.dark l.right
  exact c.became l.left (l.other o c.rev) l.ne l.fst
    (l.far o c.right.a c.right.edge wz) (o.tri l.snd.symm c.right.b.adj)
    (fun h e => (l.only h e).imp_right Or.inr)

lemma Ring7.kept (c : Ring7 G D z p v q s w r) (o : Opt G D)
    (l : Link G D f v x) (k : Own G D f t) :
    Own G (turn D v w z s) f t := by
  have vz : v ≠ z := by rintro rfl; exact dark_out c.left.dark l.right
  have fz : f ≠ z := by rintro rfl; exact dark_out c.left.dark l.left
  have vs : v ≠ s := by rintro rfl; exact c.right.b.out o l.right
  have fs : f ≠ s := by rintro rfl; exact c.right.b.out o l.left
  exact c.became l.left l.ne (l.other o c) k.adj
    (l.farSolo o c.left.a c.left.edge vz fz k)
    (l.farSolo o c.left.b c.join vs fs k) (fun h e => .inl (k.only h e))

lemma Ring7.otherLink (c : Ring7 G D z p v q s w r) (o : Opt G D)
    (k : Solo G D f t) (l : Link G D f v x) : ∃ y, Link G D f w y := by
  obtain ⟨o',c',-⟩ := c.rotate o
  by_contra none
  have pair : Pair G (turn D v w z s) f x t v := by
    refine ⟨c.leftOwn o l,c.kept o l k.own,l.dist k.own,?_,c'.left.dark,l.snd.symm⟩
    intro a ha
    rcases c.changed o l.left l.ne (l.other o c) ha with u|u|u
    · exact .inr (k.uniq u)
    · exact .inl (u.unique o l)
    · exact (none ⟨a,u⟩).elim
  rcases c'.only o' pair with rfl|rfl
  · exact dark_out c.left.dark l.left
  · exact c.right.b.out o l.left

lemma Link.limit (l : Link G D f v x) (o : Opt G D)
    (k : Solo G D f t) (h : Pair G D v p q z)
    (ea : G.Adj x a) (ha : Dark G D a) (eb : G.Adj x b) (hb : Dark G D b) : a = b := by
  obtain ⟨o',dk,-⟩ := h.step o
  have fv := l.ne
  have xt : ¬G.Adj p x := o.tri l.snd.symm h.a.adj
  have keep : Own G (shift D v p) f x := by
    refine ⟨ms.mpr (.inr ⟨fv,l.left⟩),l.fst,?_⟩
    intro a ha ex
    rcases ms.mp ha with rfl|m
    · exact (xt ex).elim
    · exact (l.only m.2 ex).resolve_right m.1
  have far : ¬G.Adj p t := fun e => o.five k.own.adj e.symm h.a.adj.symm l.snd l.fst.symm
  have nz : v ≠ z := fun eq => dark_out h.dark (eq ▸ l.right)
  have xz := l.far o h.a h.edge nz
  have da := dk.mpr (.inr ⟨by rintro rfl; exact xz ea.symm,ha⟩)
  have db := dk.mpr (.inr ⟨by rintro rfl; exact xz eb.symm,hb⟩)
  have k' : Pair G (shift D v p) f x t b := by
    refine ⟨keep,k.own.survives fv far,l.dist k.own,?_,db,eb⟩
    intro y hy
    rcases hy.lossOrGain l.left fv l.right with m|m
    · exact .inr (k.uniq m)
    · exact .inl (m.unique o l)
  exact k'.contact o' da ea

structure Opp (G : SimpleGraph V) (D : Finset V) (z p v q s w r f t x y : V) : Prop where
  ring : Ring7 G D z p v q s w r
  one : Solo G D f t
  fst : Link G D f v x
  snd : Link G D f w y

lemma Opp.rev (h : Opp G D z p v q s w r f t x y) :
    Opp G D z r w s q v p f t y x := ⟨h.ring.rev,h.one,h.snd,h.fst⟩

lemma Opp.dist (h : Opp G D z p v q s w r f t x y) (o : Opt G D) : x ≠ y := by
  rintro rfl
  exact h.ring.left.apart h.ring.right o (h.ring.ne o) h.fst.snd h.snd.snd

lemma Opp.changed (h : Opp G D z p v q s w r f t x y) (o : Opt G D) :
    ∀ {a}, Own G (turn D v w z s) f a ↔ a = t ∨ a = x ∨ a = y := by
  intro a
  constructor
  · intro m
    rcases h.ring.changed o h.one.own.mem h.fst.ne h.snd.ne m with n|n|n
    · exact .inl (h.one.uniq n)
    · exact .inr (.inl (n.unique o h.fst))
    · exact .inr (.inr (n.unique o h.snd))
  · rintro (rfl|rfl|rfl)
    · exact h.ring.kept o h.fst h.one.own
    · exact h.ring.leftOwn o h.fst
    · exact h.ring.rightOwn o h.snd

lemma Opp.tCold (h : Opp G D z p v q s w r f t x y) (o : Opt G D) :
    ¬ Hot G (turn D v w z s) t := by
  rintro ⟨a,da,ea⟩
  rcases (h.ring.rotate o).2.2.mp da with rfl|m
  · exact h.fst.ne (h.one.own.only h.fst.right ea.symm).symm
  · exact h.one.cold o ⟨a,m.2,ea⟩

lemma Opp.noTouch (h : Opp G D z p v q s w r f t x y) (o : Opt G D)
    (m : Pair G (turn D v w z s) d a b v) : ¬G.Adj b t := by
  obtain ⟨o',c,-⟩ := h.ring.rotate o
  rcases c.only o' m with rfl|rfl
  · have be := (m.unique o' c.left).2
    rw [be]
    exact fun edge => o.five h.one.own.adj.symm h.snd.fst h.snd.snd.symm h.ring.right.a.adj edge
  · have be := (m.unique o' c.right).2
    rw [be]
    exact h.one.own.noCross h.snd.right h.snd.ne.symm

end

/-! Exclude links between singletons and pair centers via two rotations. -/

section

lemma sameDark (e : fog G S = fog G D) (h : Dark G D x) : Dark G S x :=
  mem_fog.mp (by rw [e]; exact mem_fog.mpr h)

lemma Opp.block (h : Opp G D z p v q s w r f t x y) (o : Opt G D)
    (cold : ¬ Hot G (turn D v w z s) y) : Block G (turn D v w z s) t := by
  obtain ⟨o',c,-⟩ := h.ring.rotate o
  have ax := h.ring.leftOwn o h.fst
  have bt := h.ring.kept o h.fst h.one.own
  have only : ∀ {a}, Own G (turn D v w z s) f a → Hot G (turn D v w z s) a → a = x := by
    intro a oa ha
    rcases (h.changed o).mp oa with rfl|rfl|rfl
    · exact (h.tCold o ha).elim
    · rfl
    · exact (cold ha).elim
  rcases exchange o' ax bt (h.fst.dist h.one.own) c.left.dark h.fst.snd.symm only with b|⟨_,_,_,m,e⟩
  · exact b
  · exact (h.noTouch o m e).elim

lemma Opp.after (h : Opp G D z p v q s w r f t x y) (o : Opt G D)
    (one : Solo G (turn D v w z s) g u) (e : G.Adj u t) :
    Pair G (shift (turn D v w z s) g u) f x y v := by
  obtain ⟨o',c,-⟩ := h.ring.rotate o
  have eq := (one.flip o').2.1
  obtain ⟨-,cut⟩ := one.cut o' (h.ring.kept o h.fst h.one.own) e
  refine ⟨cut.mpr ⟨h.ring.leftOwn o h.fst,h.fst.dist h.one.own⟩,
    cut.mpr ⟨h.ring.rightOwn o h.snd,h.snd.dist h.one.own⟩, h.dist o, ?_,
    sameDark eq c.left.dark, h.fst.snd.symm⟩
  intro a ha
  exact ((h.changed o).mp (cut.mp ha).1).resolve_left (cut.mp ha).2

/-- Contact at an old link would force two dark neighbors at a new link. -/
lemma Opp.cold (h : Opp G D z p v q s w r f t x y) (o : Opt G D) :
    ¬ Hot G D x := by
  rintro ⟨a,da,ea⟩
  obtain ⟨o',c,dk⟩ := h.ring.rotate o
  have vz : v ≠ z := fun e => dark_out h.ring.left.dark (e ▸ h.fst.right)
  have az : a ≠ z := by
    rintro rfl
    exact h.fst.far o h.ring.left.a h.ring.left.edge vz ea.symm
  have av : a ≠ v := fun e => dark_out da (e.symm ▸ h.fst.right)
  have da' := dk.mpr (.inr ⟨az,da⟩)
  have nx := h.fst.dist h.one.own
  have ny := h.snd.dist h.one.own
  have ax := h.ring.leftOwn o h.fst
  have by' := h.ring.rightOwn o h.snd
  have kt := h.ring.kept o h.fst h.one.own
  by_cases hy : Hot G (turn D v w z s) y
  · obtain ⟨b,ob,hb,g,u,one,e⟩ := multi o' ax by' (h.dist o) ⟨a,da',ea⟩ hy
    obtain ⟨oo,eq,on'⟩ := one.flip o'
    obtain ⟨l,cut⟩ := one.cut o' ob e
    rcases (h.changed o).mp ob with m|m|m
    · subst b
      exact h.tCold o hb
    · subst b
      obtain ⟨j,dj,ej⟩ := hy
      have pair : Pair G (shift (turn D v w z s) g u) f y t j := by
        refine ⟨cut.mpr ⟨by',(h.dist o).symm⟩,cut.mpr ⟨kt,nx.symm⟩,ny,?_,sameDark eq dj,ej⟩
        intro i hi
        have ⟨pr,neq⟩ := cut.mp hi
        rcases (h.changed o).mp pr with ai|ai|ai
        · exact .inr ai
        · exact (neq ai).elim
        · exact .inl ai
      exact av (l.limit oo on' pair ea (sameDark eq da') h.fst.snd.symm (sameDark eq c.left.dark))
    · subst b
      have pair : Pair G (shift (turn D v w z s) g u) f x t v := by
        refine ⟨cut.mpr ⟨ax,h.dist o⟩,cut.mpr ⟨kt,ny.symm⟩,nx,?_,
          sameDark eq c.left.dark,h.fst.snd.symm⟩
        intro i hi
        have ⟨pr,neq⟩ := cut.mp hi
        rcases (h.changed o).mp pr with ai|ai|ai
        · exact .inr ai
        · exact .inl ai
        · exact (neq ai).elim
      exact av (pair.contact oo (sameDark eq da') ea)
  · obtain ⟨g,u,one,e⟩ := h.block o hy
    obtain ⟨oo,eq,-⟩ := one.flip o'
    exact av ((h.after o one e).contact oo (sameDark eq da') ea)

lemma Opp.secondCold (h : Opp G D z p v q s w r f t x y) (o : Opt G D) :
    ¬Hot G (turn D v w z s) y := by
  rintro ⟨a,da,ea⟩
  rcases (h.ring.rotate o).2.2.mp da with eq|old
  · subst a
    exact h.ring.left.apart h.ring.right o (h.ring.ne o) ea.symm h.snd.snd
  · exact h.rev.cold o ⟨a,old.2,ea⟩

lemma Pair.notSolo (k : Pair G D d p q z) (h : Solo G D g u) : d ≠ g := by
  rintro rfl
  exact k.ne ((h.uniq k.a).trans (h.uniq k.b).symm)

lemma Pair.keep (k : Pair G D d p q z) (o : Opt G D) (h : Solo G D g u)
    (pa : ¬G.Adj u p) (qa : ¬G.Adj u q) (none : ¬ ∃ i, Link G D g d i) :
    Pair G (shift D g u) d p q z := by
  have n := k.notSolo h
  refine ⟨k.a.survives n pa,k.b.survives n qa,k.ne,?_,sameDark (h.flip o).2.1 k.dark,k.edge⟩
  intro i hi
  rcases hi.lossOrGain k.mem n h.own.mem with x|x
  · exact k.exacts x
  · exact (none ⟨i,x.symm⟩).elim

lemma Link.exclude (l : Link G D f v x) (o : Opt G D) (k : Own G D f t) (a : Own G D v p)
    (ut : G.Adj u t) (uf : u ≠ f) (uv : u ≠ v) : ¬G.Adj u p :=
  fun e => o.six ut k.adj.symm l.fst l.snd.symm a.adj e.symm
    uf (l.dist k).symm l.ne (l.dist a) uv.symm (a.ne k l.ne.symm)

/-- After exposing v, the forced singleton is linked to both z and s. -/
lemma Opp.next (h : Opp G D z p v q s w r f t x y) (o : Opt G D)
    (one : Solo G (turn D v w z s) g u) (e : G.Adj u t) :
    ∃ i j, Opp G (turn D v w z s) v p z r w s q g u i j := by
  obtain ⟨o',c,-⟩ := h.ring.rotate o
  obtain ⟨oo,-,-⟩ := one.flip o'
  have pair := h.after o one e
  have uf : u ≠ f := fun eq => one.own.out o' (eq.symm ▸ (h.ring.leftOwn o h.fst).mem)
  have uv : u ≠ v := by rintro rfl; exact dark_far c.left.dark one.own.mem one.own.adj
  have uw := one.own.ne c.right.b (c.right.notSolo one).symm
  have up := h.fst.exclude o h.one.own h.ring.left.a e uf uv
  have uq := h.fst.exclude o h.one.own h.ring.left.b e uf uv
  have ur := h.snd.exclude o h.one.own h.ring.right.a e uf uw
  have ew : ¬G.Adj u w :=
    fun ew => o.five e h.one.own.adj.symm h.snd.fst h.snd.snd.symm ew.symm
  have gain : ∃ i, Link G (turn D v w z s) g z i := by
    by_contra no
    have ns : ¬∃ j, Link G (turn D v w z s) g s j := by
      rintro ⟨j,l⟩
      exact no (c.rev.otherLink o' one l)
    have stay : Ring7 G (shift (turn D v w z s) g u) v p z r w s q :=
      ⟨c.left.keep o' one up ur no,c.right.keep o' one uq ew ns,c.join⟩
    rcases stay.only oo pair with rfl|rfl
    · exact dark_out h.ring.left.dark h.fst.left
    · exact h.ring.right.b.out o h.fst.left
  obtain ⟨i,li⟩ := gain
  obtain ⟨j,lj⟩ := c.otherLink o' one li
  exact ⟨i,j,c,one,li,lj⟩

/-- Both opposite rotations are evaluated in the same set, obtained
by flipping the original singleton. -/
lemma Opp.produce (h : Opp G D z p v q s w r f t x y) (o : Opt G D) :
    ∃ g i j, Pair G (shift D f t) g i j z ∧ G.Adj s j ∧ j ≠ q := by
  obtain ⟨g,u,one,e⟩ := h.block o (h.secondCold o)
  obtain ⟨i,j,n⟩ := h.next o one e
  have o' := (h.ring.rotate o).1
  have change : ∀ {a}, Own G D g a ↔ a = u ∨ a = i ∨ a = j := by
    intro a
    have he := n.changed o' (a := a)
    rw [h.ring.back o] at he
    exact he
  have gu : Own G D g u := change.mpr (.inl rfl)
  obtain ⟨_,cut⟩ := h.one.cut o gu e.symm
  have he := (h.one.flip o).2.1
  refine ⟨g,i,j,⟨?_,?_,n.dist o',?_,sameDark he h.ring.left.dark,n.fst.snd.symm⟩,
    n.snd.snd,n.snd.dist n.ring.right.a⟩
  · exact cut.mpr ⟨change.mpr (.inr (.inl rfl)),n.fst.dist one.own⟩
  · exact cut.mpr ⟨change.mpr (.inr (.inr rfl)),n.snd.dist one.own⟩
  · intro a ha
    exact (change.mp (cut.mp ha).1).resolve_left (cut.mp ha).2

lemma Opp.impossible (h : Opp G D z p v q s w r f t x y) (o : Opt G D) : False := by
  obtain ⟨g,i,j,m,sj,jq⟩ := h.produce o
  obtain ⟨d,a,b,n,qb,bs⟩ := h.rev.produce o
  have o' := (h.one.flip o).1
  have ne : g ≠ d := by
    rintro rfl
    have eq := (m.unique o' n).2
    exact o.tri h.ring.join sj (eq.symm ▸ qb.symm)
  exact jq (o.quad (n.joined m o' ne.symm) sj.symm h.ring.join.symm qb bs)

theorem noLink (o : Opt G D) (k : Solo G D f t) (l : Link G D f v x)
    (a : Pair G D v p q z) : False := by
  obtain ⟨s,w,r,c⟩ := a.ring o
  obtain ⟨y,b⟩ := c.otherLink o k l
  exact Opp.impossible ⟨c,k,l,b⟩ o

end

/-! Reducing private sets and exposing the neighbors of a dark vertex. -/

section

abbrev Active (G : SimpleGraph V) (D : Finset V) (d : V) :=
  ∃ p, Own G D d p ∧ Hot G D p

abbrev Paired (G : SimpleGraph V) (D : Finset V) (d : V) :=
  ∃ p q z, Pair G D d p q z

lemma shrink (o : Opt G D) (act : Active G D d) (none : ¬Paired G D d) :
    ∃ q, Own G D d q ∧ Block G D q ∧ ∃ p, Own G D d p ∧ Hot G D p ∧ p ≠ q := by
  obtain ⟨p,a,hp⟩ := act
  by_cases many : ∃ q, Own G D d q ∧ Hot G D q ∧ p ≠ q
  · obtain ⟨q,b,hq,n⟩ := many
    obtain ⟨x,m,_,block⟩ := multi o a b n hp hq
    refine ⟨x,m,block,?_⟩
    by_cases e : x = p
    · subst x
      exact ⟨q,b,hq,n.symm⟩
    exact ⟨p,a,hp,Ne.symm e⟩
  have only : ∀ {x}, Own G D d x → Hot G D x → x = p := by
    intro x hx ht
    by_contra e
    exact many ⟨x,hx,ht,Ne.symm e⟩
  obtain ⟨q,b,n⟩ : ∃ q, Own G D d q ∧ q ≠ p := by
    by_contra miss
    have solo : Solo G D d p :=
      ⟨a, fun {x} h => by by_contra e; exact miss ⟨x,h,e⟩⟩
    exact solo.cold o hp
  obtain ⟨z,hz,ez⟩ := hp
  obtain ⟨s,l,np,nq⟩ : ∃ s, Own G D d s ∧ s ≠ p ∧ s ≠ q := by
    by_contra miss
    refine none ⟨p,q,z,a,b,n.symm,?_,hz,ez⟩
    intro x hx
    by_cases xp : x = p
    · exact .inl xp
    right
    by_contra xq
    exact miss ⟨x,hx,xp,xq⟩
  rcases exchange o a b n.symm hz ez only with block | ⟨w,r,t,k,e⟩
  · exact ⟨q,b,block,p,a,⟨z,hz,ez⟩,n.symm⟩
  rcases exchange o a l np.symm hz ez only with block | ⟨v,i,j,m,ej⟩
  · exact ⟨s,l,block,p,a,⟨z,hz,ez⟩,np.symm⟩
  by_cases eq : w = v
  · subst v
    have tj := (k.unique o m).2
    subst j
    have dt : d ≠ t := by rintro rfl; exact k.b.out o a.mem
    exact (nq (o.quad l.adj ej.symm e b.adj.symm dt)).elim
  exact (o.five b.adj e.symm (k.joined m o eq) ej l.adj.symm).elim

theorem paired (o : Opt G D) (act : Active G D d) : Paired G D d := by
  suffices aux : ∀ n : ℕ, ∀ {S : Finset V}, Opt G S → Active G S d →
      (privNbrs G S d).card ≤ n → Paired G S d from aux _ o act le_rfl
  intro n
  induction n with
  | zero =>
    intro S os ac le
    obtain ⟨x,hx,_⟩ := ac
    have := card_pos.mpr (show (privNbrs G S d).Nonempty from ⟨x,hx.toMem os⟩)
    omega
  | succ n ih =>
    intro S os ac le
    by_contra no
    obtain ⟨q,b,⟨f,t,h,e⟩,p,a,hp,np⟩ := shrink os ac no
    obtain ⟨o',eq,one⟩ := h.flip os
    obtain ⟨link,cut⟩ := h.cut os b e
    have sub : privNbrs G (shift S f t) d ⊂ privNbrs G S d := by
      constructor
      · intro x hx
        exact (cut.mp (own_of_mem link.right hx)).1.toMem os
      · intro back
        exact (cut.mp (own_of_mem link.right (back (b.toMem os)))).2 rfl
    have lt := card_lt_card sub
    obtain ⟨i,j,z,k⟩ := ih o' ⟨p,cut.mpr ⟨a,np⟩,(hot_eq eq).mpr hp⟩ (by omega)
    exact noLink o' one link k

/-- If the centers adjacent to x all lack active private neighbors,
x replaces them at a saving. -/
theorem shared (o : Opt G D) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (ea : G.Adj a x) (eb : G.Adj b x) : ∃ d, d ∈ D ∧ G.Adj d x ∧ Active G D d := by
  let U := D.filter (fun d => G.Adj d x)
  have mu {d} : d ∈ U ↔ d ∈ D ∧ G.Adj d x := mem_filter
  have sub : U ⊆ D := filter_subset _ _
  have two : 2 ≤ U.card := by
    have ss : ({a,b} : Finset V) ⊆ U := by
      intro d md
      simp only [mem_insert,mem_singleton] at md
      rcases md with rfl|rfl
      · exact mu.mpr ⟨ha,ea⟩
      · exact mu.mpr ⟨hb,eb⟩
    simpa [ne] using card_le_card ss
  let S := insert x (D \ U)
  have ms' {y} : y ∈ S ↔ y = x ∨ y ∈ D ∧ ¬G.Adj y x := by
    simp only [S,mem_insert,mem_sdiff,mu]
    tauto
  have mx : x ∈ S := ms'.mpr (.inl rfl)
  by_contra bad
  have lost : ∀ {y}, Dark G S y → Dark G D y ∨
      ∃ d, G.Adj d x ∧ G.Adj d y ∧ ¬ Hot G D y := by
    intro y hy
    by_cases h : IsDominatedBy G D y
    · right
      rcases h with m|⟨d,hd,e⟩
      · have far : ¬G.Adj y x := fun z => dark_far hy mx z.symm
        exact (dark_out hy (ms'.mpr (.inr ⟨m,far⟩))).elim
      have near : ∀ {d}, d ∈ D → G.Adj d y → G.Adj d x := by
        intro a m h
        by_contra n
        exact dark_far hy (ms'.mpr (.inr ⟨m,n⟩)) h
      have ed := near hd e
      have own : Own G D d y := by
        refine ⟨hd,e,?_⟩
        intro a m h
        by_contra n
        exact dark_out hy ((o.quad h e.symm ed (near m h).symm n).symm ▸ mx)
      exact ⟨d,ed,e,fun ht => bad ⟨d,hd,ed,y,own,ht⟩⟩
    · exact .inl h
  have ok : IsIndepVEDom G S := by
    constructor
    · intro i hi j hj e
      rcases ms'.mp hi with rfl|l <;> rcases ms'.mp hj with rfl|r
      · exact e.ne rfl
      · exact r.2 e.symm
      · exact l.2 e
      · exact o.ind _ l.1 _ r.1 e
    · apply isVEDominating_iff_indep_undom.mpr
      intro i j hi hj e
      rcases lost hi with l|⟨v,vx,vi,iv⟩ <;> rcases lost hj with r|⟨w,wx,wj,jw⟩
      · exact o.dark l r e
      · exact jw ⟨i,l,e.symm⟩
      · exact iv ⟨j,r,e⟩
      · exact o.five vx.symm vi e wj.symm wx
  have h := o.le ok
  have sz : S.card ≤ (D \ U).card + 1 := card_insert_le _ _
  have sd := card_sdiff_add_card_eq_card sub
  omega

noncomputable def near (G : SimpleGraph V) (D : Finset V) (z : V) :=
  D.filter (fun d => ∃ x, G.Adj d x ∧ G.Adj x z)

lemma mn : d ∈ near G D z ↔ d ∈ D ∧ ∃ x, G.Adj d x ∧ G.Adj x z := mem_filter

/-- Decrease the number of centers at distance two from z while keeping z dark. -/
lemma reduce (o : Opt G D) (hz : Dark G D z) (ha : a ∈ D) (hb : b ∈ D)
    (ne : a ≠ b) (ea : G.Adj a x) (eb : G.Adj b x) (e : G.Adj x z) :
    ∃ S, Opt G S ∧ Dark G S z ∧ (near G S z).card < (near G D z).card := by
  obtain ⟨d,hd,ed,act⟩ := shared o ha hb ne ea eb
  obtain ⟨p,q,t,k⟩ := paired o act
  have px : p ≠ x := by
    rintro rfl
    exact ne ((k.a.only ha ea).trans (k.a.only hb eb).symm)
  have zt : z ≠ t := by
    rintro rfl
    exact px (o.quad k.a.adj k.edge e.symm ed.symm
      (by rintro rfl; exact dark_out hz hd))
  obtain ⟨o',step,-⟩ := k.step o
  refine ⟨_,o',step.mpr (.inr ⟨zt,hz⟩),card_lt_card ⟨?_,?_⟩⟩
  · intro f hf
    obtain ⟨m,y,fy,yz⟩ := mn.mp hf
    rcases ms.mp m with eq|m'
    · subst f
      exact (o.five k.a.adj fy yz e.symm ed.symm).elim
    exact mn.mpr ⟨m'.2,y,fy,yz⟩
  · intro sub
    have mm := (mn.mp (sub (mn.mpr ⟨hd,x,ed,e⟩))).1
    exact (ms.mp mm).elim k.a.adj.ne (fun h => h.1 rfl)

/-- All neighbors of a specified dark vertex can be made private simultaneously. -/
theorem exposed (o : Opt G D) (hz : Dark G D z) :
    ∃ S, Opt G S ∧ Dark G S z ∧ ∀ x, G.Adj x z → ∃ d q, Pair G S d x q z := by
  let C := (univ : Finset (Finset V)).filter (fun S => Opt G S ∧ Dark G S z)
  have hm {S : Finset V} : S ∈ C ↔ Opt G S ∧ Dark G S z := by simp [C]
  obtain ⟨S,hs,best⟩ := C.exists_min_image (fun S => (near G S z).card)
    ⟨D, hm.mpr ⟨o,hz⟩⟩
  obtain ⟨os,dz⟩ := hm.mp hs
  refine ⟨S,os,dz,?_⟩
  intro x ex
  have dom : IsDominatedBy G S x := (os.mini.1.2 _ _ ex).resolve_right dz
  obtain ⟨d,hd,ed⟩ := dom.resolve_left (fun h => dark_far dz h ex)
  have own : Own G S d x := by
    refine ⟨hd,ed,?_⟩
    intro a ha ea
    by_contra ne
    obtain ⟨T,ot,dt,lt⟩ := reduce os dz ha hd ne ea ed ex
    exact (not_lt_of_ge (best T (hm.mpr ⟨ot,dt⟩))) lt
  have hot : Hot G S x := ⟨z,dz,ex⟩
  obtain ⟨p,q,t,k⟩ := paired os ⟨x,own,hot⟩
  obtain rfl := (k.exacts own).resolve_right (by rintro rfl; exact k.cold os hot)
  exact ⟨d,q,k.contact os dz ex ▸ k⟩

/-- In particular every nonisolated dark vertex belongs to a rotatable seven-cycle
for some optimal set. -/
theorem onCycle (o : Opt G D) (hz : Dark G D z) (e : G.Adj p z) :
    ∃ S v q s w r, Opt G S ∧ Ring7 G S z p v q s w r ∧
      ∀ x, G.Adj x z → x = p ∨ x = r := by
  obtain ⟨S,os,_,all⟩ := exposed o hz
  obtain ⟨v,q,k⟩ := all p e
  obtain ⟨s,w,r,c⟩ := k.ring os
  refine ⟨S,v,q,s,w,r,os,c,?_⟩
  intro x ex
  obtain ⟨d,b,m⟩ := all x ex
  rcases c.only os m with rfl|rfl
  · exact .inl (m.unique os c.left).1
  · exact .inr (m.unique os c.right).1

theorem darkDegree [DecidableRel G.Adj] (o : Opt G D) (hz : Dark G D z) :
    G.degree z ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h : (G.neighborFinset z).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨_,_,_,_,_,r,_,_,all⟩ := onCycle o hz ((G.mem_neighborFinset z p).mp hp).symm
    have sub : G.neighborFinset z ⊆ {p,r} := by
      intro x hx
      rw [mem_insert,mem_singleton]
      exact all x ((G.mem_neighborFinset z x).mp hx).symm
    exact (card_le_card sub).trans (by simpa using card_insert_le p ({r} : Finset V))
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    decide

lemma efficient_of_lit (o : Opt G D) (lit : IsDominating G D) : IsEfficientDom G D := by
  refine ⟨o.ind,lit,?_⟩
  intro x _ a ha b hb ea eb
  by_contra ne
  obtain ⟨_,_,_,_,_,z,dz,_⟩ := shared o ha hb ne ea eb
  exact dz (lit z)

/-- The missing implication for the minimum-degree-three conjecture. -/
theorem efficient [DecidableRel G.Adj] (hg : (7 : ℕ∞) ≤ G.egirth)
    (deg : ∀ v, 3 ≤ G.degree v) (hw : IsWellVECovered G) :
    ∃ D, IsEfficientDom G D := by
  obtain ⟨D,o⟩ := exists_opt hg hw
  refine ⟨D,efficient_of_lit o ?_⟩
  intro z
  by_contra hz
  have hi := darkDegree o hz
  have lo := deg z
  omega

end

/-! Without a minimum degree, the only connected exception is a seven-cycle. -/

section

lemma Pair.four (k : Pair G D v p q z) (o : Opt G D)
    (c : Ring7 G D z p v q s w r) [DecidableRel G.Adj] :
    G.degree z ≤ 2 ∧ G.degree p ≤ 2 ∧ G.degree v ≤ 2 ∧ G.degree q ≤ 2 := by
  obtain ⟨o1,c1⟩ := c.step o
  obtain ⟨o2,c2,-⟩ := c.rotate o
  obtain ⟨o3,c3,-⟩ := c1.rotate o1
  exact ⟨darkDegree o k.dark,darkDegree o3 c3.left.dark,
    darkDegree o2 c2.left.dark,darkDegree o1 c1.left.dark⟩

lemma Ring7.distinct (c : Ring7 G D z p v q s w r) (o : Opt G D) :
    [z,p,v,q,s,w,r].Nodup := by
  have vw := c.ne o
  have vn := c.left.mem
  have wn := c.right.mem
  have pn := c.left.a.out o
  have qn := c.left.b.out o
  have rn := c.right.a.out o
  have sn := c.right.b.out o
  have zn := dark_out c.left.dark
  have zp : z ≠ p := c.left.edge.ne.symm
  have zq : z ≠ q := by rintro rfl; exact dark_far c.left.dark vn c.left.b.adj
  have zs : z ≠ s := by rintro rfl; exact dark_far c.left.dark wn c.right.b.adj
  have zr : z ≠ r := c.right.edge.ne.symm
  have pq := c.left.ne
  have rs := c.right.ne
  have ps := c.left.a.ne c.right.b vw
  have pr := c.left.a.ne c.right.a vw
  have qs := c.left.b.ne c.right.b vw
  have qr := c.left.b.ne c.right.a vw
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

lemma degree_two_exhausts [DecidableRel G.Adj] (bd : G.degree x ≤ 2)
    (a : G.Adj x p) (b : G.Adj x q) (ne : p ≠ q) (e : G.Adj x y) :
    y = p ∨ y = q := by
  let A := G.neighborFinset x
  have sub : ({p,q} : Finset V) ⊆ A := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    change i ∈ G.neighborFinset x
    rw [G.mem_neighborFinset]
    rcases hi with rfl|rfl
    · exact a
    · exact b
  have eq : ({p,q} : Finset V) = A := eq_of_subset_of_card_le sub (by
    simpa [A,ne,card_neighborFinset_eq_degree] using bd)
  have m : y ∈ A := (G.mem_neighborFinset x y).mpr e
  rw [← eq,mem_insert,mem_singleton] at m
  exact m

/-- The cycle is a component because each of its vertices can be dark. -/
lemma Ring7.iso (c : Ring7 G D z p v q s w r) (o : Opt G D)
    [DecidableRel G.Adj] (hc : G.Connected) :
    Nonempty (cycleGraph 7 ≃g G) := by
  let F : Fin 7 → V := [z,p,v,q,s,w,r].get
  have inj : Function.Injective F := List.nodup_iff_injective_get.mp (c.distinct o)
  have all : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    decide
  obtain ⟨dz,dp,dv,dq⟩ := c.left.four o c
  obtain ⟨-,dr,dw,ds⟩ := c.right.four o c.rev
  have row : ∀ i : Fin 7, G.degree (F i) ≤ 2 ∧ G.Adj (F i) (F (i+1)) := by
    intro i
    rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨dz,c.left.edge.symm⟩
    · exact ⟨dp,c.left.a.adj.symm⟩
    · exact ⟨dv,c.left.b.adj⟩
    · exact ⟨dq,c.join⟩
    · exact ⟨ds,c.right.b.adj.symm⟩
    · exact ⟨dw,c.right.a.adj⟩
    · exact ⟨dr,c.right.edge⟩
  have prev : ∀ i, G.Adj (F i) (F (i-1)) := by
    intro i
    have h := (row (i-1)).2.symm
    simpa using h
  have only : ∀ i y, G.Adj (F i) y → y = F (i+1) ∨ y = F (i-1) := by
    intro i y h
    have n : ∀ j : Fin 7, j + 1 ≠ j - 1 := by decide
    exact degree_two_exhausts (row i).1 (row i).2 (prev i) (fun e => n i (inj e)) h
  have onto : Function.Surjective F := by
    intro y
    have reach := (reachable_iff_reflTransGen _ _).mp (hc.preconnected (F 0) y)
    induction reach with
    | refl => exact ⟨0,rfl⟩
    | @tail a b _ e ih =>
      obtain ⟨i,rfl⟩ := ih
      rcases only i b e with eq|eq
      · exact ⟨_,eq.symm⟩
      · exact ⟨_,eq.symm⟩
  refine ⟨⟨Equiv.ofBijective F ⟨inj,onto⟩,?_⟩⟩
  intro i j
  change G.Adj (F i) (F j) ↔ (cycleGraph 7).Adj i j
  have cond : ∀ i j : Fin 7, (cycleGraph 7).Adj i j ↔ j = i+1 ∨ j = i-1 := by
    decide
  rw [cond]
  constructor
  · exact fun h => (only i (F j) h).imp (@inj _ _) (@inj _ _)
  · rintro (rfl|rfl)
    · exact (row _).2
    · exact prev _

theorem efficient_or_cycle [Nontrivial V] (hc : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth) (hw : IsWellVECovered G) :
    (∃ D, IsEfficientDom G D) ∨ Nonempty (cycleGraph 7 ≃g G) := by
  obtain ⟨D,o⟩ := exists_opt hg hw
  by_cases dom : IsDominating G D
  · exact .inl ⟨D,efficient_of_lit o dom⟩
  right
  obtain ⟨z,hz⟩ := not_forall.mp dom
  obtain ⟨y,hy⟩ := exists_ne z
  obtain ⟨p,hp⟩ := (hc.preconnected z y).nonempty_neighborSet_left hy.symm
  have e : G.Adj z p := hp
  obtain ⟨_,_,_,_,_,_,os,c,-⟩ := onCycle o hz e.symm
  exact c.iso os hc

end

/-! The exception is sharp. -/

section

theorem cycle_obstruction (iso : cycleGraph 7 ≃g G) : ¬ ∃ D, IsEfficientDom G D := by
  rintro ⟨D,he⟩
  have deg : ∀ x : V, G.degree x = 2 := by
    intro x
    obtain ⟨j,rfl⟩ := iso.surjective x
    exact (iso.degree_eq j).trans (cycleGraph_degree_three_le (n := 4))
  have card : Fintype.card V = 7 := by
    rw [← Fintype.card_congr iso.toEquiv]
    exact Fintype.card_fin 7
  have sum := efficientDom_sum_degree_add_one he
  simp only [deg, Finset.sum_const, smul_eq_mul, card] at sum
  omega

theorem exception_iff [Nontrivial V] (hc : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth) (hw : IsWellVECovered G) :
    (¬ ∃ D, IsEfficientDom G D) ↔ Nonempty (cycleGraph 7 ≃g G) := by
  refine ⟨(efficient_or_cycle hc hg hw).resolve_left,?_⟩
  rintro ⟨iso⟩
  exact cycle_obstruction iso

abbrev apart7 (a b : Fin 7) := a - b = 3 ∨ b - a = 3
abbrev sees7 (a x : Fin 7) := x = a ∨ (cycleGraph 7).Adj a x

lemma seven_pair (a b : Fin 7) (h : apart7 a b) :
    IsVEDominating (cycleGraph 7) {a,b} := by
  have test : ∀ i j : Fin 7, apart7 i j → ∀ x y : Fin 7, (cycleGraph 7).Adj x y →
      (sees7 i x ∨ sees7 j x) ∨ (sees7 i y ∨ sees7 j y) := by decide
  have cv {i x : Fin 7} (m : i ∈ ({a,b} : Finset (Fin 7))) (e : sees7 i x) :
      IsDominatedBy (cycleGraph 7) {a,b} x :=
    e.elim (fun h => .inl (h.symm ▸ m)) (fun h => .inr ⟨i,m,h⟩)
  intro x y e
  exact (test a b h x y e).imp
    (fun w => w.elim (cv (by simp)) (cv (by simp)))
    (fun w => w.elim (cv (by simp)) (cv (by simp)))

theorem seven_size {A : Finset (Fin 7)} (m : IsMinIndepVEDom (cycleGraph 7) A) :
    A.card = 2 := by
  have lo : ¬A.card ≤ 1 := by
    intro h
    obtain ⟨i,hi⟩ : ∃ i : Fin 7, ∀ a ∈ A, a = i := by
      by_cases ne : A.Nonempty
      · obtain ⟨i,hi⟩ := ne
        exact ⟨i,fun a ha => card_le_one.mp h a ha i hi⟩
      · exact ⟨0,fun a ha => (ne ⟨a,ha⟩).elim⟩
    have test : ∀ i : Fin 7, ∃ u v : Fin 7, (cycleGraph 7).Adj u v ∧
        ¬sees7 i u ∧ ¬sees7 i v := by decide
    have cv : ∀ {x}, IsDominatedBy (cycleGraph 7) A x → sees7 i x := by
      rintro x (hx|⟨a,ha,e⟩)
      · exact .inl (hi x hx)
      · exact .inr (hi a ha ▸ e)
    obtain ⟨u,v,uv,nu,nv⟩ := test i
    exact (m.1.2 u v uv).elim (fun e => nu (cv e)) (fun e => nv (cv e))
  have hi : ¬2 < A.card := by
    intro h
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
    have test : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
        ¬(cycleGraph 7).Adj a b → ¬(cycleGraph 7).Adj a c → ¬(cycleGraph 7).Adj b c →
        apart7 a b ∨ apart7 a c ∨ apart7 b c := by decide
    have bad {i j} (mi : i ∈ A) (mj : j ∈ A) (apart : apart7 i j) : False := by
      have sub : ({i,j} : Finset (Fin 7)) ⊆ A := by
        intro u hu
        rcases mem_insert.mp hu with rfl|k
        · exact mi
        · exact mem_singleton.mp k |>.symm ▸ mj
      have lt : ({i,j} : Finset (Fin 7)).card < A.card :=
        lt_of_le_of_lt (by simpa using card_insert_le i ({j} : Finset (Fin 7))) h
      exact m.2 _ ⟨sub,fun back => (not_lt_of_ge (card_le_card back)) lt⟩
        ⟨isIndep_mono sub m.1.1,seven_pair i j apart⟩
    rcases test a b c ab ac bc (m.1.1 _ ha _ hb) (m.1.1 _ ha _ hc) (m.1.1 _ hb _ hc)
      with k|k|k
    · exact bad ha hb k
    · exact bad ha hc k
    · exact bad hb hc k
  omega

theorem seven_well : IsWellVECovered (cycleGraph 7) :=
  fun _ _ m n => (seven_size m).trans (seven_size n).symm

end

/-! The girth bound and the original conjecture. -/

section

/-- This imports Quintero's Theorem 1.3 and supplies the missing implication. -/
theorem girth_bound [Nonempty V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v) (hw : IsWellVECovered G) :
    G.egirth ≤ 6 := by
  by_contra h
  have hg : (7 : ℕ∞) ≤ G.egirth :=
    (ENat.add_one_le_iff (by simp : (6 : ℕ∞) ≠ ⊤)).mpr (lt_of_not_ge h)
  obtain ⟨_,he⟩ := efficient hg deg hw
  exact no_girth_7_efficient_dom hg deg hw he

theorem conjecture_5_6 [DecidableRel G.Adj] (hc : G.Connected)
    (deg : ∀ v, 3 ≤ G.degree v) (hg : G.egirth = 7) : ¬ IsWellVECovered G := by
  have : Nonempty V := hc.nonempty
  intro h
  have bd := girth_bound deg h
  rw [hg] at bd
  exact (by decide : ¬(7 : ℕ∞) ≤ 6) bd

theorem dominated_bound [Nonempty V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v) (hw : IsWellVEDominated G) :
    G.egirth ≤ 6 :=
  girth_bound deg (isWellVEDominated_imp_isWellVECovered hw)

end

end SevenCycle

#print axioms SevenCycle.noLink
#print axioms SevenCycle.darkDegree
#print axioms SevenCycle.efficient
#print axioms SevenCycle.exception_iff
#print axioms SevenCycle.seven_well
#print axioms WellVECovered.no_girth_7_efficient_dom
#print axioms SevenCycle.girth_bound
#print axioms SevenCycle.conjecture_5_6
#print axioms SevenCycle.dominated_bound
