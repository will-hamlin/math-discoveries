import FiniteTable

/-! A finite certificate for every later cell in the triangular table.
In column q the bound is q plus a row-dependent offset. A frozen row
requires no reserve for future increases. -/

namespace Chomp.Gate

def budget (b : Nat → Nat) (n u r : Nat) :=
  if r < n then b r else r-u

def policy (g : Grid) (b : Nat → Nat) (n u : Nat) : Bool :=
  decide (u < n) && allLt (fun r =>
    decide (b r < n-u) && decide (g r r < n+(n-u)) &&
      (decide (g (n-1) r < n) ||
        (decide (0 < b r) && allLt (fun s => decide (b s < b r)) r &&
          allLt (fun t => decide (g t (min r t) < n+b r)) n))) n

variable {g : Grid} {b : Nat → Nat} {q r n u : Nat}

theorem initial (h : valid g n = true) (cert : policy g b n u = true)
    (hr : r < n) :
    b r < n-u ∧ D r < n+(n-u) ∧
      (f (n-1) r < n ∨ (0 < b r ∧ (∀ s < r, b s < b r) ∧
         ∀ t < n, f t (min r t) < n+b r)) := by
  have a := (allLt_iff _ _).mp ((Bool.and_eq_true _ _).mp cert).2 r hr
  simp only [Bool.and_eq_true,Bool.or_eq_true,allLt_iff,decide_eq_true_eq] at a
  have e := table_sound h hr (Nat.le_refl r)
  change D r = _ at e
  rw [e,table_sound h (by omega) (by omega : r ≤ n-1)]
  refine ⟨a.1.1,a.1.2,?_⟩
  rcases a.2 with d | ⟨⟨v,w⟩,z⟩
  · exact .inl d
  · refine .inr ⟨v,w,?_⟩
    intro t ht
    rw [table_sound h ht (Nat.min_le_right r t)]
    exact z t ht

theorem ready (h : valid g n = true) (cert : policy g b n u = true) (r : Nat) :
    (r < n ∧ f (n-1) r < n) ∨
      (0 < budget b n u r ∧
       (∀ s < r, budget b n u s < budget b n u r) ∧
       ∀ t < n, f t (min r t) < n + budget b n u r) := by
  have un : u < n := of_decide_eq_true ((Bool.and_eq_true _ _).mp cert).1
  by_cases rn : r < n
  · rcases (initial h cert rn).2.2 with z | ⟨v,w,l⟩
    · exact .inl ⟨rn,z⟩
    · right
      rw [budget,if_pos rn]
      refine ⟨v,?_,l⟩
      intro s hs
      rw [budget,if_pos (by omega)]
      exact w s hs
  right
  rw [budget,if_neg rn]
  refine ⟨by omega,?_,?_⟩
  · intro s hs
    rw [budget]
    split
    next sn => have := (initial h cert sn).1; omega
    next => omega
  · intro t ht
    have a := (initial h cert ht).2.1
    rw [Nat.min_eq_right (by omega : t ≤ r)]
    change D t < _
    omega

/-- Induct on the sum of the indices. Every possible reply to a board
at the proposed boundary would need a smaller cell to equal that boundary. -/
theorem envelope (h : valid g n = true) (cert : policy g b n u = true)
    (nq : n ≤ q) (rq : r ≤ q) : f q r ≤ q + budget b n u r := by
  generalize e : q+r = a
  induction a using Nat.strongRecOn generalizing q r with
  | ind a ih =>
    rcases ready h cert r with ⟨rn,old⟩ | ⟨pos,inc,past⟩
    · have start := frozen (show r ≤ n-1 by omega) (show f (n-1) r ≤ n-1 by omega)
      rw [freeze start (show f (n-1) r ≤ q by omega)]
      omega
    apply Nat.le_of_not_lt
    intro bad
    rcases cover rq (show r < q + budget b n u r by omega) bad with
      ⟨t,lt,hit⟩ | ⟨s,lt,hit⟩
    · by_cases tn : t < n
      · have := past _ tn
        omega
      have j := ih (t+min r t) (by omega) (show n ≤ t by omega)
        (Nat.min_le_right r t) rfl
      by_cases eq : min r t = r
      · rw [eq] at hit j
        omega
      have := inc (min r t) (by omega)
      omega
    · have := ih (q+s) (by omega) nq (show s ≤ q by omega) rfl
      have := inc s lt
      omega

def prefixCheck (g : Grid) (n u cut : Nat) : Bool :=
  allLt (fun q => allLt (fun r => decide (r < cut) || decide (g q r + u ≤ q+r)) (q+1)) n

theorem extend (h : valid g n = true) (cert : policy g b n u = true)
    {cut : Nat} (small : prefixCheck g n u cut = true)
    (middle : ∀ r < n, cut ≤ r → b r + u ≤ r)
    (cr : cut ≤ r) (rq : r ≤ q) : f q r + u ≤ q+r := by
  by_cases qn : q < n
  · have a := (allLt_iff _ _).mp ((allLt_iff _ _).mp small q qn) r (by omega)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    rw [table_sound h qn rq]
    omega
  have a := envelope h cert (show n ≤ q by omega) rq
  have un : u < n := of_decide_eq_true ((Bool.and_eq_true _ _).mp cert).1
  unfold budget at a
  split at a
  next rn => have := middle r rn cr; omega
  next => omega

end Chomp.Gate
