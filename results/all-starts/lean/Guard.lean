import Switch
namespace NoSplit
variable {x y : Board} {N P t u : Int} {i j k b : Nat} {d : Bool}

/-- During a play in which the extra move is required, the least
nonunit cannot have odd index once a single unit remains, until we
exercise the choice at a switch board. -/
def EvenLow (x : Board) := ∀ j, Low x j → j%2 = 0

theorem EvenLow.kept (e : EvenLow x) (v : Inv d x) (h : Active x i)
    (deny : i = 2 → ¬Switch x) : EvenLow (step x i) := by
  intro j p
  obtain ⟨lo,l,a,below⟩ := p
  by_cases small : j = 2
  · subst j; decide
  have s := below 2 (by decide) (by omega)
  have pos := h.1
  by_cases one : i = 1
  · subst i
    have up : step x 1 2 = x 2+1 := step_up _ (by decide)
    have := v.good 2
    omega
  by_cases two : i = 2
  · subst i
    have l₁ : step x 2 1 = x 1-1 := by simp [step,change,single,prev];omega
    rw [step_down _ (by decide)] at s
    exact False.elim (deny rfl ⟨by omega,by omega⟩)
  have large : 3 ≤ i := by omega
  rw [immobile x (by omega) (.inl (by omega))] at l
  have up := step_up x h.1
  have nn := v.good (i+1)
  have bound : j ≤ i+1 := by
    by_cases t : j ≤ i+1
    · exact t
    have := below (i+1) (by omega) (by omega)
    omega
  by_cases touch : j = i+1
  · subst j
    have orig : Low x (i-1) := by
      refine ⟨by omega,l,(h.high (by omega)).2,?_⟩
      intro k hk le
      have t := below k hk (by omega)
      rwa [immobile x (by omega) (.inl (by omega))] at t
    have := e _ orig
    omega
  by_cases same : j = i
  · subst j
    rw [step_down _ (by omega)] at a
    have := v.cap i large
    omega
  have lower := elsewhere x i j touch
  refine e j ⟨lo,l,by omega,?_⟩
  intro k hk le
  have t := below k hk le
  rwa [immobile x (by omega) (.inl (by omega))] at t

structure Guard (d : Bool) (x : Board) (u : Int) : Prop where
  inv : Inv d x
  live : x 2 = 3 → 1 ≤ x 1
  clear : d = false → Switch x → Clear x
  track : u = 1 → EvenLow x

theorem Guard.keep (p : Guard d x u) (ch : Choice d x i)
    (block : d = false → ¬Switch x)
    (deny : u = 1 → i = 2 → ¬Switch x) : Guard (!d) (step x i) u := by
  have v := p.inv
  have w := regular v ch p.live
  refine ⟨w,?_,?_,fun e => (p.track e).kept v ch.1 (deny e)⟩
  · intro high
    have t := v.twice
    have t' := w.twice
    have pos := ch.1.1
    cases d with
    | true => simp [extra] at t'; omega
    | false =>
      simp [extra] at t
      by_cases one : i = 1
      · subst i
        have low : 2 ≤ x 1 := ch.1.2
        have a : step x 1 2 = x 2+1 := step_up _ (by decide)
        have b : step x 1 1 = x 1-2 := by simp [step,change,single,prev];omega
        have : x 1 ≠ 2 := fun eq => block rfl ⟨eq,by omega⟩
        omega
      · have := elsewhere x i 2 (by omega)
        omega
  · intro d' s
    cases d with
    | false => simp at d'
    | true => exact after_clear v ch s

end NoSplit
