import Goal
namespace Seven

theorem projection (x : Board) (g : Nat) (top : weight x ≤ g) :
    loss7 x g ↔ loss x := by
  induction eq : weight x using Nat.strongRecOn generalizing x g with
  | ind n ih =>
    rw [loss7,loss]
    constructor
    · intro p y m q
      have mo := m
      unfold moore drops at mo
      let h := if weight x = weight y + 1 then g-1 else g
      have lh : weight y ≤ h := by unfold h; split <;> omega
      have sm : weight y < n := by omega
      have step : exactTwo x g y h := by
        unfold exactTwo
        refine ⟨m.1,?_,?_,?_,?_⟩
        · unfold weight at top; omega
        · unfold weight at lh; omega
        · unfold h unit; split <;> omega
        · unfold h; split <;> omega
      exact p y h step ((ih _ sm y h lh rfl).mpr q)
    · intro p y h m q
      have mo := m
      unfold exactTwo unit at mo
      have sm : weight y < n := by omega
      have lh : weight y ≤ h := by omega
      exact p y ⟨m.1,by omega⟩ ((ih _ sm y h lh rfl).mp q)

theorem projected {y : Board} {t : Nat} (p : Shift y t) : MooreShift y := by
  intro x sx
  let g := weight x + weight (plus x y)
  rw [←projection x g (by unfold g; omega), ←projection _ (g+t) (by unfold g; omega)]
  exact p x g sx (by unfold g weight; omega)

theorem even (x : Board) (ha : x.a%2=0) (hb : x.b%2=0) (hc : x.c%2=0)
    (hd : x.d%2=0) (he : x.e%2=0) (hf : x.f%2=0) : loss x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [loss]
    intro y m q
    let z : Board := ⟨2*y.a-x.a,2*y.b-x.b,2*y.c-x.c,2*y.d-x.d,2*y.e-x.e,2*y.f-x.f⟩
    simp only [moore,drops,unit,ordered,weight] at m eq
    have mz : moore y z := by
      simp only [z,moore,drops,unit,ordered,weight]
      omega
    rw [loss] at q
    have lt : weight z < n := by unfold moore at mz; unfold weight at *; omega
    apply q _ mz (ih _ lt z _ _ _ _ _ _ rfl)
    all_goals simp only [z]; omega

end Seven
