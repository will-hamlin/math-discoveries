import Large

namespace Seven
set_option maxHeartbeats 2400000

/-- The first four piles contain only zeros and ones. -/
def tiny (x : Board) : Prop :=
  (x.d=0 ∧ x.e%2=0 ∧ x.f%2=0) ∨
  (x.c=0 ∧ x.d=1 ∧ x.e%2=1 ∧ x.f%2=1) ∨
  (x.a=0 ∧ x.b=1 ∧ x.e%2=1 ∧ x.f%2=0) ∨
  (x.a=1 ∧ x.e%2=0 ∧ x.f%2=1) ∨
  (x.a=1 ∧ x.f=1)

theorem sterile {x y : Board} (s : x.d≤1) (m : moore x y) (p : tiny x) :
    ¬ tiny y := by
  simp only [moore,drops,ordered,unit,weight] at m
  rcases p with p|p|p|p|p <;> rintro (q|q|q|q|q) <;> omega

theorem find {x : Board} (hx : ordered x) (s : x.d≤1) (denial : ¬ tiny x) :
    ∃ y, moore x y ∧ tiny y := by
  rcases x with ⟨a,b,c,d,e,f⟩
  simp only [ordered] at hx s
  have k : (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=1) ∨
      (a=0 ∧ b=0 ∧ c=1 ∧ d=1) ∨
      (a=0 ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by omega
  rcases k with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have odds : (e%2=0 ∧ f%2=0) ∨ (e%2=0 ∧ f%2=1) ∨
        (e%2=1 ∧ f%2=0) ∨ (e%2=1 ∧ f%2=1) := by omega
    rcases odds with q|q|q|q
    · exfalso; apply denial; simp [tiny] <;> omega
    · refine ⟨⟨0,0,0,0,e,f-1⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,0,e-1,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,0,e-1,f-1⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
  · have odds : (e%2=0 ∧ f%2=0) ∨ (e%2=0 ∧ f%2=1) ∨
        (e%2=1 ∧ f%2=0) ∨ (e%2=1 ∧ f%2=1) := by omega
    rcases odds with q|q|q|q
    · refine ⟨⟨0,0,0,0,e,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e-1,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e,f-1⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · exfalso; apply denial; simp [tiny] <;> omega
  · have odds : (e%2=0 ∧ f%2=0) ∨ (e%2=0 ∧ f%2=1) ∨
        (e%2=1 ∧ f%2=0) ∨ (e%2=1 ∧ f%2=1) := by omega
    rcases odds with q|q|q|q
    · refine ⟨⟨0,0,0,0,e,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e-1,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e,f-1⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
  · have odds : (e%2=0 ∧ f%2=0) ∨ (e%2=0 ∧ f%2=1) ∨
        (e%2=1 ∧ f%2=0) ∨ (e%2=1 ∧ f%2=1) := by omega
    rcases odds with q|q|q|q
    · refine ⟨⟨0,1,1,1,e-1,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · refine ⟨⟨0,1,1,1,e-1,f-1⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · exfalso; apply denial; simp [tiny] <;> omega
    · refine ⟨⟨0,0,0,1,e,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
  · have odds : (e%2=0 ∧ f%2=0) ∨ (e%2=0 ∧ f%2=1) ∨
        (e%2=1 ∧ f%2=0) ∨ (e%2=1 ∧ f%2=1) := by omega
    rcases odds with q|q|q|q
    · refine ⟨⟨0,1,1,1,e-1,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · exfalso; apply denial; simp [tiny] <;> omega
    · refine ⟨⟨0,1,1,1,e,f⟩,?_⟩
      simp [moore,drops,ordered,unit,weight,tiny] <;> omega
    · by_cases t : e=1
      · simp [tiny] at denial
        refine ⟨⟨0,1,1,1,e,f-1⟩,?_⟩
        simp [moore,drops,ordered,unit,weight,tiny] <;> omega
      · refine ⟨⟨1,1,1,1,e-1,f⟩,?_⟩
        simp [moore,drops,ordered,unit,weight,tiny] <;> omega

theorem binary (x : Board) (sx : ordered x) (small : x.d ≤ 1) :
    loss x ↔ tiny x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have child {y : Board} (m : moore x y) : loss y ↔ tiny y := by
      have v := m
      unfold moore drops unit at v
      exact ih _ (by omega) y m.1.2.1 (by omega) rfl
    rw [loss]
    constructor
    · intro p
      apply Classical.byContradiction
      intro w
      obtain ⟨y,m,v⟩ := find sx small w
      exact p y m ((child m).mpr v)
    · intro p y m w
      exact sterile small m p ((child m).mp w)

end Seven
