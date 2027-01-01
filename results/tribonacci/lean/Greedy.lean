import Values

namespace Longest.Rules
open Move

/-- The chosen move acts at the largest input index among all legal moves. -/
def High (r : Rules) (x : Board) (m : Move) : Prop :=
  r.Enabled x m ∧ ∀ n, r.Enabled x n → lastBox n ≤ lastBox m

def Greedy (r : Rules) (x : Board) : List Move → Prop
  | [] => r.Terminal x
  | m :: ms => r.High x m ∧ Greedy r (r.step x m) ms

def Small (r : Rules) (x : Board) := ∀ j, 0 < j → x j ≤ r.c

def Shortest (r : Rules) (x : Board) (ms : List Move) :=
  r.Complete x ms ∧ ∀ zs, r.Complete x zs → ms.length ≤ zs.length

variable {r : Rules} {x : Board} {b i n : Nat} {m : Move} {ms zs : List Move}

theorem exists_high (f : Budget x b) (e : r.Enabled x m) :
    ∃ p, r.High x p := by
  have cap : ∀ p, r.Enabled x p → lastBox p ≤ b := by
    intro p hp
    have one : 1 ≤ x (lastBox p) := by
      have := r.hc
      cases p with
      | split i =>
        have := hp.high
        simp only [lastBox]
        omega
      | combine i => exact Int.le_trans r.hc (hp.full (u := i) (Nat.le_refl i) (by omega))
    have w := Int.mul_le_mul_of_nonneg_right one (Int.le_of_lt (weight_pos (lastBox p)))
    rw [Int.one_mul] at w
    have := mass_dominates hp.good (u := lastBox p) (n := lastBox p + 1) (by omega)
    have := f (lastBox p + 1)
    have t : weight (lastBox p) ≤ (b : Int) := by omega
    unfold weight at t
    split at t <;> omega
  clear f
  induction b with
  | zero => exact ⟨m, e, fun p hp => Nat.le_trans (cap p hp) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases atTop : ∃ p, r.Enabled x p ∧ lastBox p = b+1
    · obtain ⟨p, hp, he⟩ := atTop
      exact ⟨p, hp, fun q hq => by rw [he]; exact cap q hq⟩
    · apply ih
      intro p hp
      have := cap p hp
      have : lastBox p ≠ b+1 := fun eq => atTop ⟨p, hp, eq⟩
      omega

theorem greedy_exists (r : Rules) (f : Budget x b) (g : Good x) :
    ∃ ms, r.Greedy x ms := by
  induction b generalizing x with
  | zero =>
    exact ⟨[], by rw [Greedy]; exact ⟨g, fun _ e => Nat.lt_irrefl 0 (f.drop e).1⟩⟩
  | succ b ih =>
    by_cases h : ∃ m, r.Enabled x m
    · obtain ⟨m, e⟩ := h
      obtain ⟨p, hp⟩ := exists_high f e
      obtain ⟨ms, hm⟩ := ih (f.drop hp.1).2 hp.1.after
      exact ⟨p :: ms, by rw [Greedy]; exact ⟨hp, hm⟩⟩
    · exact ⟨[], by rw [Greedy]; exact ⟨g, fun m en => h ⟨m, en⟩⟩⟩

theorem start_small (r : Rules) (n : Nat) : r.Small (start n) := by
  intro u hu
  have := r.hc
  simp only [start, dot, if_neg (Nat.ne_of_gt hu)]
  omega

theorem place_last (i : Nat) : lastBox (place i) = i := by
  unfold place
  split <;> simp_all [lastBox]

theorem place_cost (i : Nat) : cost (place i) = 1 := by
  unfold place
  split <;> rfl

theorem Small.canonical (a : r.Small x) (e : r.Enabled x m) : m = place (lastBox m) := by
  cases m with
  | combine i => simp [place, lastBox, Nat.ne_of_gt e.pos]
  | split j =>
    cases j with
    | zero => rfl
    | succ i =>
      have := e.high
      have := a (i+1) (by omega)
      omega

/-- Even at a truncated window, a legal combine and a full next box
    always enable the next higher combine. -/
theorem up_one (e : r.Enabled x (place i)) (t : r.c ≤ x (i+1)) :
    r.Enabled x (place (i+1)) := by
  refine ⟨place_ok _, fun u => ?_⟩
  have h := e.2 u
  have g := e.good u
  rw [place_need] at h ⊢
  unfold window at h ⊢
  grind

theorem preserved_small (a : r.Small x) (h : r.High x m) : r.Small (r.step x m) := by
  have tag := a.canonical h.1
  let i := lastBox m
  have lo : x (i+1) < r.c := by
    apply Int.lt_of_not_ge
    intro sat
    have e : r.Enabled x (place i) := by rw [show place i = m from tag.symm]; exact h.1
    have t := h.2 _ (up_one e sat)
    rw [place_last] at t
    unfold i at t
    omega
  intro u hu
  change m = place i at tag
  rw [tag]
  unfold step change
  have nn := r.need_nonneg (place i) u
  have := a u hu
  rw [place_give]
  split
  · next h => subst u; omega
  · omega

theorem Greedy.fixed (a : r.Small x) (p : r.Greedy x ms) :
    r.Complete x ms ∧ work ms = ms.length := by
  induction ms generalizing x with
  | nil =>
    rw [Greedy] at p
    exact ⟨⟨by rw [Legal]; trivial, by rw [run]; exact p⟩, rfl⟩
  | cons m zs ih =>
    rw [Greedy] at p
    obtain ⟨d, h⟩ := ih (preserved_small a p.1) p.2
    refine ⟨d.cons p.1.1, ?_⟩
    rw [work, h, List.length_cons]
    have cc := congrArg cost (a.canonical p.1.1)
    rw [place_cost] at cc
    omega

theorem Greedy.unique (a : r.Small x) (p : r.Greedy x ms) (q : r.Greedy x zs) :
    ms = zs := by
  induction ms generalizing zs x with
  | nil =>
    rw [Greedy] at p
    cases zs with
    | nil => rfl
    | cons m zs => rw [Greedy] at q; exact False.elim (p.2 _ q.1.1)
  | cons m ms ih =>
    rw [Greedy] at p
    cases zs with
    | nil => rw [Greedy] at q; exact False.elim (q.2 _ p.1.1)
    | cons n zs =>
      rw [Greedy] at q
      have eq := Nat.le_antisymm (q.1.2 _ p.1.1) (p.1.2 _ q.1.1)
      have same := (a.canonical p.1.1).trans ((congrArg place eq).trans (a.canonical q.1.1).symm)
      subst n
      rw [ih (preserved_small a p.1) p.2 q.2]

def extras : List Move → Nat
  | [] => 0
  | m :: ms => (1 - cost m) + extras ms

theorem length_eq (ms : List Move) : ms.length = work ms + extras ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.length_cons, work, extras]
    have : cost m ≤ 1 := by
      cases m with
      | combine => simp [cost]
      | split j => cases j <;> simp [cost]
    omega

theorem excess (a : r.Small x) (p : r.Greedy x ms) (q : r.Complete x zs) :
    zs.length = ms.length + extras zs := by
  obtain ⟨c, e⟩ := p.fixed a
  rw [length_eq zs, fixed_work q c, e]

theorem optimal (a : r.Small x) (p : r.Greedy x ms) : r.Shortest x ms :=
  ⟨(p.fixed a).1, fun _ z => by have := excess a p z; omega⟩

theorem generalized (r : Rules) (n : Nat) :
    ∃ ms, r.Greedy (start n) ms ∧ r.Shortest (start n) ms ∧
      (∀ zs, r.Greedy (start n) zs → ms = zs) ∧
      ∀ zs, r.Complete (start n) zs → zs.length = ms.length + extras zs := by
  obtain ⟨ms, p⟩ := greedy_exists r (start_budget n) (start_good n)
  have a := start_small r n
  exact ⟨ms, p, optimal a p, fun _ => p.unique a, fun _ => excess a p⟩

def tribonacci : Rules := ⟨1, 2, by decide, by decide⟩

theorem conjecture_3_5 (n : Nat) :
    (∃ ms, tribonacci.Greedy (start n) ms) ∧
    ∀ ms, tribonacci.Greedy (start n) ms → tribonacci.Shortest (start n) ms :=
  ⟨greedy_exists _ (start_budget n) (start_good n), fun _ => optimal (start_small _ _)⟩

end Longest.Rules
