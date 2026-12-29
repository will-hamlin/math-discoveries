import Reduction

/-! A finite binary decision tree checks every combination of ordinary
marks and optional exposures. Closing a branch requires that no untested
bit remains. The only valid shortcuts are a null attack or a spare. -/
namespace Strip
set_option linter.unusedSimpArgs false

inductive Plan where
  | result (r : Nat) (recipe : Recipe)
  | test (i : Nat) (off on : Plan)

def attack (x : Pos) (e z : Nat) := push x (z &&& x.b) (z &&& e)

def checkOne (c : Catalog) (a : Nat) (x : Pos) (e z r : Nat) (t : Recipe) : Bool :=
  let y := attack x e z
  if r == 0 then decide (z = 0 ∨ ¬sub y.b (near y.w))
  else decide (sub r y.b) && reduce c a (play y r) (e &&& (play y r).w) t

def run (c : Catalog) (a : Nat) (x : Pos) (e z left : Nat) : Plan → Bool
  | .result r t => (left == 0) && checkOne c a x e z r t
  | .test i off on =>
    run c a x e z (left ∖ₘ 2^i) off &&
    run c a x e (z ||| 2^i) (left ∖ₘ 2^i) on

def check (c : Catalog) (a : Nat) (x : Pos) (e : Nat) (p : Plan) : Bool :=
  decide (apart x.b e ∧ Safe a x e) && run c a x e 0 (x.b ||| e) p

def Answered (n a : Nat) (x : Pos) (e z : Nat) : Prop :=
  z ≠ 0 → clean (attack x e z) → ∃ r, legal (attack x e z) r ∧
    Lift n a (play (attack x e z) r) (e &&& (play (attack x e z) r).w)

variable {n a e z r left : Nat} {x : Pos} {c : Catalog}

theorem checkOne_ok {t : Recipe} (known : c.all n)
    (h : checkOne c a x e z r t = true) : Answered n a x e z := by
  intro hz hc
  simp only [checkOne] at h
  split at h
  · rw [decide_eq_true_eq] at h
    exact (h.resolve_left hz hc).elim
  · rename_i hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨r,⟨by simpa using hr,h.1⟩,reduction known h.2⟩

theorem run_ok {p : Plan} (known : c.all n) (h : run c a x e z left p = true)
    (v : Nat) (hv : sub v left) : Answered n a x e (z ||| v) := by
  induction p generalizing z left v with
  | result r t =>
    simp only [run,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,h⟩ := h
    rw [sub_zero hv,Nat.or_zero]
    exact checkOne_ok known h
  | test i off on ho hn =>
    simp only [run,Bool.and_eq_true] at h
    by_cases hit : has v i
    · have g := hn h.2 (v ∖ₘ 2^i) (sub_diff ((diff_sub _ _).trans hv) (apart_diff _ _))
      have eq : z ||| 2^i ||| (v ∖ₘ 2^i) = z ||| v := by
        apply ext
        intro j
        simp only [hor,hdiff,hpow]
        grind
      rwa [eq] at g
    · apply ho h.1 v (sub_diff hv ?_)
      apply disjoint.mpr
      intro j hj
      rw [hpow]
      rintro rfl
      exact hit hj

theorem check_ok {p : Plan} (known : c.all n) (h : check c a x e p = true) :
    Verified n a x e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.2,?_⟩
  intro m y hm hy nz hc
  have inc := union_sub (hm.trans (incl_left _ e)) (hy.trans (incl_right x.b _))
  have v := run_ok known h.2 (m ||| y) inc
  have eq : attack x e (m ||| y) = push x m y := by
    have one : (m ||| y) &&& x.b = m := by
      apply ext
      intro i
      have hb := subset.mp hm i
      have he := subset.mp hy i
      have ha := disjoint.mp h.1.1 i
      simp only [hand,hor]
      grind
    have two : (m ||| y) &&& e = y := by
      apply ext
      intro i
      have hb := subset.mp hm i
      have he := subset.mp hy i
      have ha := disjoint.mp h.1.1 i
      simp only [hand,hor]
      grind
    rw [attack,one,two]
  rw [Nat.zero_or,Answered,eq] at v
  exact v nz hc

def Steps (c d : Catalog) : Prop := ∀ n, c.all n → d.all (n+1)

theorem steps_both (c l r : Catalog) (a : Steps c l) (b : Steps c r) :
    Steps c (.fork l r) := fun n h => ⟨a n h,b n h⟩

def Next (c : Catalog) (t : Tile) : Prop := ∀ n, c.all n → t.holds n → t.holds (n+1)

theorem next_one (c : Catalog) (t : Tile) (p : Plan) (h : check c t.a t.x t.e p = true) :
    Next c t := fun _ known v => lift_step v (check_ok known h)

theorem next_two (c : Catalog) (t : Tile) (p q : Plan)
    (h : check c 0 t.x t.e p = true)
    (g : (decide (t.a ≠ 0) && check c (t.a+25) (pad t.x (cap t.a 1)) t.e q) = true) :
    Next c t := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  exact fun _ known v => lift_split g.1 v (check_ok known h) (check_ok known g.2)

theorem row_step (c : Catalog) (i : Nat) (t : Tile) (eq : c.get i = t) (v : Next c t) :
    Steps c (.leaf t) := by
  intro n known
  exact v n known (eq ▸ Catalog.at_index known i)

theorem complete (c : Catalog) (steps : Steps c c) (n : Nat) : c.all n := by
  induction n with
  | zero => exact c.zero
  | succ n ih => exact steps n ih

end Strip
