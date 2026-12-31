import Board

/-! Characterize translations using only games with one pile held at
zero. No finiteness assumption on the losing sets of these games. -/

namespace SetNim
variable {n : Nat} {g : Game n} {x y z : V n} {s t : Nat}

/-- A boundary position is in at least one of the one-pile deletions. -/
def Boundary (x : V n) := ∃ i, x i=0

def flat (n t : Nat) : V n := fun _ => t
@[simp] theorem value (n t : Nat) (i : Fin n) : flat n t i=t := rfl
@[simp] theorem flat_zero (n : Nat) : flat n 0=0 := rfl
theorem flat_plus (n s t : Nat) : flat n s + flat n t = flat n (s+t) := rfl

theorem basepoint (hn : 0<n) (x : V n) : ∃ b t, Boundary b ∧ x=b+flat n t := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind r ih =>
    by_cases k : Boundary x
    · exact ⟨x,0,k,(add_zero x).symm⟩
    have l : (1 : V n) ≤ x := by
      intro i
      have h : x i ≠ 0 := fun a => k ⟨i,a⟩
      rw [one]
      omega
    have e := rest l
    have lt : mass (x-1) < r := by
      have t := mass_add (1 : V n) (x-1)
      have p := coord (1 : V n) ⟨0,hn⟩
      rw [one] at p
      rw [e] at t
      omega
    obtain ⟨b,t,h,f⟩ := ih _ lt _ rfl
    rw [f,comm,assoc] at e
    exact ⟨b,t+1,h,e.symm⟩

theorem on_boundary (h : Boundary x) (m : Move g x y) : Boundary y := by
  obtain ⟨i,t⟩ := h
  obtain ⟨d,_,_,rfl⟩ := m
  rw [plus] at t
  exact ⟨i,by omega⟩

/-- An obstruction is a move from a lifted boundary loss to a
boundary loss, with a positive difference in levels. -/
def Separated (g : Game n) : Prop :=
  ∀ {x y t}, Boundary x → Boundary y → P g x → P g y → 0<t →
    ¬ Move g (x+flat n t) y

theorem no_cross (h : Separated g) (a : Boundary x) (b : Boundary y)
    (px : P g x) (py : P g y) : ¬ Move g (x+flat n t) (y+flat n s) := by
  rintro ⟨d,ne,legal,e⟩
  have le : s ≤ t := by
    obtain ⟨i,w⟩ := a
    have := congrFun e i
    simp only [plus,value,w] at this
    omega
  have sub : Move g (x+flat n (t-s)) y := by
    refine ⟨d,ne,legal,?_⟩
    funext i
    have := congrFun e i
    simp only [plus,value] at *
    omega
  by_cases same : t=s
  · rw [same,Nat.sub_self,flat_zero,add_zero] at sub
    exact apart px py sub
  exact h a b px py (by omega) sub

theorem levels (hn : 0<n) (h : Separated g) (a : Boundary x) (t : Nat) :
    P g (x+flat n t) ↔ P g x := by
  induction eq : mass (x+flat n t) using Nat.strongRecOn generalizing x t with
  | ind r ih =>
    constructor
    · intro p
      apply Classical.byContradiction
      intro w
      obtain ⟨y,m,py⟩ := reply w
      have mv := m.add (flat n t)
      have small : mass (y+flat n t) < r := eq ▸ mv.lt
      exact apart p ((ih _ small (on_boundary a m) t rfl).mpr py) mv
    · intro p
      rw [P]
      intro z m k
      obtain ⟨y,s,b,rfl⟩ := basepoint hn z
      have small : mass (y+flat n s) < r := eq ▸ m.lt
      exact no_cross h a b p ((ih _ small b s rfl).mp k) m

theorem shift (h : Invariant g 1) (x : V n) (t : Nat) :
    P g (x+flat n t) ↔ P g x := by
  have e : flat n t = copies t 1 := by funext i; simp [copies]
  rw [e]
  exact multiples h x t

theorem all_ones (hn : 0<n) : Invariant g 1 ↔ Separated g := by
  constructor
  · intro k x y t _ _ px py _
    exact apart ((shift k x t).mpr px) py
  · intro h
    have live : (1 : V n) ≠ 0 := by
      intro e
      have := congrFun e ⟨0,hn⟩
      simp at this
    refine ⟨live,fun _ => Nat.le_refl _,?_⟩
    intro x
    obtain ⟨b,t,a,rfl⟩ := basepoint hn x
    rw [assoc]
    exact (levels hn h a (t+1)).trans (levels hn h a t).symm

/-- On deleting vertex i, translate the color class opposite i. -/
def across (z : V n) (i : Fin n) := if z i = 0 then z else 1-z

theorem across_zero (z : V n) (i : Fin n) : across z i i = 0 := by
  unfold across
  split
  · assumption
  · simp only [minus,one]; omega

/-- Equivalences in the deleted games only. Both positions have a
zero in the same place, so all their followers stay in that game. -/
def Passes (g : Game n) (z : V n) :=
  ∀ i, ∀ b : V n, b i=0 → (P g (b+across z i) ↔ P g b)

theorem complement (h : Invariant g 1) (a : Invariant g z) (x : V n) :
    P g (x+(1-z)) ↔ P g x := by
  have le : z ≤ 1 := a.2.1
  have eq : x+(1-z)+z = x+1 := by rw [assoc,comm (1-z),rest le]
  exact (a.2.2 _).symm.trans (by rw [eq]; exact h.2.2 x)

theorem deletes (h : Invariant g 1) (a : Invariant g z) : Passes g z := by
  intro i b _
  unfold across
  split
  · exact a.2.2 b
  · exact complement h a b

theorem from_deletions (hn : 0<n) (h : Invariant g 1) (bit : Binary z)
    (live : z ≠ 0) (k : Passes g z) : Invariant g z := by
  refine ⟨live,bit,?_⟩
  intro x
  obtain ⟨b,t,base,rfl⟩ := basepoint hn x
  have e : b+flat n t+z = b+z+flat n t := by rw [assoc,comm (flat n t),← assoc]
  rw [e,shift h,shift h]
  by_cases a : ∃ i, b i=0 ∧ z i=0
  · obtain ⟨i,m,u⟩ := a
    simpa [across,u] using k i b m
  obtain ⟨i,m⟩ := base
  have v (j : Fin n) (p : b j=0) : z j ≠ 0 := fun w => a ⟨j,p,w⟩
  have u : 1-z ≤ b := by
    intro j
    have := v j
    simp only [minus,one]
    omega
  have w : (b-(1-z)) i = 0 := by simp [m]
  have dz := k i _ w
  rw [across,if_neg (v i m),comm (b-(1-z)),rest u] at dz
  have g1 : b+z = b-(1-z)+1 := by
    funext j
    have := u j
    have := bit j
    simp only [plus,minus,one] at *
    omega
  rw [g1,h.2.2]
  exact dz.symm

def OnlyOne (g : Game n) := Invariant g 1 ∧ ∀ z, Invariant g z → z=1

def Rigid (g : Game n) := ∀ z, Binary z → z ≠ 0 → Passes g z → z=1

/-- A characterization of uniqueness entirely by comparisons of
positions in proper deletions, plus a binary coloring condition. -/
theorem uniqueness (hn : 0<n) : OnlyOne g ↔ Separated g ∧ Rigid g := by
  constructor
  · rintro ⟨all,only⟩
    exact ⟨(all_ones hn).mp all,fun z bit live t =>
      only z (from_deletions hn all bit live t)⟩
  · rintro ⟨sep,rigid⟩
    have a := (all_ones hn).mpr sep
    exact ⟨a,fun z u => rigid z u.2.1 u.1 (deletes a u)⟩

end SetNim
