import Guard
import Extra

namespace NoSplit

variable {x y : Board} {N P t u : Int} {i j k b : Nat} {d : Bool}

theorem Guard.stop (p : Guard d x u) (a : Target N P y) (s : Bonus y u)
    (r : Represents x N) (c : Account x t) (h : ∀ i, ¬Active x i) :
    Tree d x (P-t+u) := by
  have v := p.inv
  have low : x 2 ≤ 2 := by
    have := extra_bounds d
    have := v.twice
    by_cases l : x 2 ≤ 2
    · exact l
    exact False.elim (h 2 ((active_iff x (by decide)).mpr ⟨by omega,
      show 1 ≤ x 1 from p.live (by omega)⟩))
  have e : Terminal x := ⟨h,no_high v.cap low⟩
  obtain ⟨eq,w⟩ := a.identify v.good v.dummy e r c
  have none : u ≠ 1 := by
    intro one
    obtain ⟨j,l,q⟩ := s.2.2.mp one
    rw [← eq] at l
    have := p.track one j l
    omega
  obtain ⟨l,h,_⟩ := s
  rw [show P-t+u = 0 by omega]
  exact .done e

theorem force_all {x : Board} {d : Bool} {t : Int} {b : Nat}
    (a : Target N P y) (s : Bonus y u) (p : Guard d x u)
    (f : Budget x b) (r : Represents x N) (c : Account x t)
    (par : (P-t+u)%2 = extra d) : Tree d x (P-t+u) := by
  have v := p.inv
  by_cases ex : ∃ j, Active x j
  · have block : d = false → ¬Switch x := by
      intro eq sw
      subst d
      exact sw.never (p.clear rfl sw) v a f r c s par
    have keep : ∀ i, Choice d x i → (u = 1 → i = 2 → ¬Switch x) →
        Tree (!d) (step x i) (P-(t+1)+u) := by
      intro i ch deny
      have next := p.keep ch block deny
      have q : (P-(t+1)+u)%2 = extra (!d) := by
        cases d <;> simp [extra] at par ⊢ <;> omega
      have drop := f.drop v.good ch.1
      exact force_all a s next drop.2 (r.step_rep ch.1) (c.raise ch.1) q
    cases d with
    | false =>
      rw [show P-t+u = P-(t+1)+u+1 by omega]
      have cap := v.twice
      simp [extra] at cap
      apply all_moves ex (no_high v.cap cap)
      exact fun i h => keep i ⟨h,by simp⟩ (fun _ _ => block rfl)
    | true =>
      obtain ⟨j,h⟩ := ex
      obtain ⟨i,ch⟩ := choice_exists true h
      by_cases special : u = 1 ∧ i = 2 ∧ Switch x
      · obtain ⟨rfl,rfl,sw⟩ := special
        exact take_extra sw v ch a f r c
      · rw [show P-t+u = P-(t+1)+u+1 by omega]
        exact .choose (.join i ch.1) (keep i ch (fun e z sw => special ⟨e,z,sw⟩))
  · exact p.stop a s r c (fun j h => ex ⟨j,h⟩)
termination_by b
decreasing_by omega

theorem winner_all (N : Int) (pos : 0 ≤ N) (a : Target N P y) (s : Bonus y u) :
    let first := decide ((P+u)%2 = 1)
    Tree first (start N) (P+u) := by
  dsimp only
  let d := decide ((P+u)%2 = 1)
  have p : Guard d (start N) u := by
    refine ⟨init_inv d N pos,?_,?_,?_⟩
    · simp [start]
    · simp [Switch,start]
    · intro _ j l
      have e := l.1
      have t := l.2.2.1
      rw [start,if_neg (by omega)] at t
      omega
  have parity : (P-0+u)%2 = extra d := by
    unfold d extra
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  simpa using force_all a s p (budget_start _ pos) (start_rep N) (start_account N) parity

theorem solution (N : Int) (pos : 0 ≤ N) :
    ∃ y P u, Target N P y ∧ Bonus y u ∧
      Tree (decide ((P+u)%2=1)) (start N) (P+u) := by
  obtain ⟨y,P,a⟩ := target_exists N pos
  by_cases b : Exception y
  · have s : Bonus y 1 := by unfold Bonus; simp [b]
    exact ⟨y,P,1,a,s,winner_all N pos a s⟩
  · have s : Bonus y 0 := by unfold Bonus; simp [b]
    exact ⟨y,P,0,a,s,winner_all N pos a s⟩

end NoSplit
