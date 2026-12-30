import Stem
import Regroup

/-! Two forks and a short shared handle determine two output bits. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

def Profile (h : Nat) (u : Wood) (a b c : Nat) :=
  ∀ x, mass x≤h →
    (g x=0 → g (x ⋄ u)=a) ∧ (g x=1 → g (x ⋄ u)=b) ∧ (2≤g x → c≤g (x ⋄ u))

def Base (h : Nat) (u : Wood) :=
  ∀ x, mass x≤h →
    (g x=0 → g (x ⋄ u)=1) ∧ (g x≠0 → 4≤g (x ⋄ u))

def fork (h : Nat) := arm (2*h+2) ⋄ arm (4*h+3)

theorem reset (h : Nat) : Base h (fork h) := by
  intro x s
  unfold fork
  rw [assoc]
  have b : mass (x ⋄ arm (2*h+2)) < 4*h+3 := by
    simp only [mass,arm,path_mass]; omega
  constructor
  · intro v
    have o : g (x ⋄ arm (2*h+2))=0 := by
      rw [parity (by omega) v]; omega
    rw [parity b o]; omega
  · intro v
    have a := halve x empty (2*h+2) (by omega)
    have t := halve _ empty _ b
    unfold arm at *
    omega

theorem layer1 (p : Base h y) : Profile h (bud y) 0 2 3 := by
  intro x s
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    have child {z : Wood} (m : Step x z) :
        (g z=0 → g (z ⋄ bud y)=0) ∧ (g z=1 → g (z ⋄ bud y)=2) ∧
        (2≤g z → 3≤g (z ⋄ bud y)) := by
      have := shrinks m
      exact ih _ (by omega) z (by omega) rfl
    have r := p x s
    have d := diff (Step.right (a:=x) (Step.take (a:=y)))
    have hit (n : Nat) (u : n<g x) :
        ∃ z, g z=n ∧ g (z ⋄ y)≠g (x ⋄ bud y) ∧
          g (z ⋄ bud y)≠g (x ⋄ bud y) ∧ mass z≤h ∧ Step x z := by
      obtain ⟨z,m,t⟩ := option u
      have := shrinks m
      exact ⟨z,t,diff (.both m .take),diff (.left m),by omega,m⟩
    have bound (q : g x≤1) :
        g (x ⋄ bud y)≤(if g x=0 then 0 else 2) := by
      apply upper
      intro w m
      cases m with
      | left k =>
        have := diff k
        have v := child k
        split <;> omega
      | right k => cases k; split <;> omega
      | both k u =>
        cases u
        have := diff k
        have t := shrinks k
        have v := p _ (by first | exact Nat.le_trans (Nat.le_of_lt t) s | omega)
        split <;> omega
    by_cases f : g x=0
    · have := bound (by omega)
      rw [if_pos f] at this
      omega
    obtain ⟨z,o,m,t,lz,sz⟩ := hit 0 (by omega)
    have vz := p z lz
    have wz := child sz
    by_cases f' : g x=1
    · have := bound (by omega)
      rw [if_neg f] at this
      omega
    obtain ⟨v,j,n,k,lv,sv⟩ := hit 1 (by omega)
    have vv := p v lv
    have wv := child sv
    omega

theorem raise (p : Base h y) (s : mass x≤h) :
    (g x=2 → g (x ⋄ bud y)=3) ∧ (3≤g x → 4≤g (x ⋄ bud y)) := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    have a := layer1 p x s
    constructor
    · intro e
      have u : g (x ⋄ bud y)≤3 := by
        apply upper
        intro w m
        cases m with
        | left k =>
          have d := diff k
          have t := shrinks k
          have v := layer1 p _ (Nat.le_trans (Nat.le_of_lt t) s)
          have j := ih _ (Nat.lt_of_lt_of_eq t eq) (Nat.le_trans (Nat.le_of_lt t) s) rfl
          omega
        | right k => cases k; have := p x s; omega
        | both k u =>
          cases u
          have t := shrinks k
          have v := p _ (Nat.le_trans (Nat.le_of_lt t) s)
          omega
      omega
    · intro e
      obtain ⟨z,m,r⟩ := option (x:=x) (n:=2) (by omega)
      have := shrinks m
      have j := ih (mass z) (by omega) (x:=z) (by omega) rfl
      have d := diff (Step.left (b:=bud y) m)
      omega

def pairFork (h : Nat) :=
  bud (fork h) ⋄ bud (fork (h + mass (bud (fork h))))

theorem cascade (h : Nat) : Profile h (pairFork h) 0 3 4 := by
  intro x s
  unfold pairFork
  rw [assoc]
  have v := layer1 (reset h) x s
  have b : mass (x ⋄ bud (fork h))≤h+mass (bud (fork h)) := by
    exact Nat.add_le_add_right s _
  have a := layer1 (reset _) _ b
  have r := raise (reset _) b
  omega

theorem layer2 (p : Profile h y 0 3 4) : Profile h (bud y) 1 2 4 := by
  intro x s
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    have child {z : Wood} (m : Step x z) :
        (g z=0 → g (z ⋄ bud y)=1) ∧ (g z=1 → g (z ⋄ bud y)=2) ∧
        (2≤g z → 4≤g (z ⋄ bud y)) := by
      have := shrinks m
      exact ih _ (by omega) z (by omega) rfl
    have r := p x s
    have d := diff (Step.right (a:=x) (Step.take (a:=y)))
    have hit (n : Nat) (u : n<g x) :
        ∃ z, g z=n ∧ g (z ⋄ y)≠g (x ⋄ bud y) ∧
          g (z ⋄ bud y)≠g (x ⋄ bud y) ∧ mass z≤h ∧ Step x z := by
      obtain ⟨z,m,t⟩ := option u
      have := shrinks m
      exact ⟨z,t,diff (.both m .take),diff (.left m),by omega,m⟩
    have bound (q : g x≤1) :
        g (x ⋄ bud y)≤(if g x=0 then 1 else 2) := by
      apply upper
      intro w m
      cases m with
      | left k =>
        have := diff k
        have v := child k
        split <;> omega
      | right k => cases k; split <;> omega
      | both k u =>
        cases u
        have := diff k
        have t := shrinks k
        have v := p _ (by first | exact Nat.le_trans (Nat.le_of_lt t) s | omega)
        split <;> omega
    by_cases f : g x=0
    · have := bound (by omega)
      rw [if_pos f] at this
      omega
    obtain ⟨z,o,m,t,lz,sz⟩ := hit 0 (by omega)
    have vz := p z lz
    have wz := child sz
    by_cases f' : g x=1
    · have := bound (by omega)
      rw [if_neg f] at this
      omega
    obtain ⟨v,j,n,k,lv,sv⟩ := hit 1 (by omega)
    have vv := p v lv
    have wv := child sv
    omega

theorem layer3 (p : Profile h y 1 2 4) : Profile h (bud y) 0 3 4 := by
  intro x s
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    have child {z : Wood} (m : Step x z) :
        (g z=0 → g (z ⋄ bud y)=0) ∧ (g z=1 → g (z ⋄ bud y)=3) ∧
        (2≤g z → 4≤g (z ⋄ bud y)) := by
      have := shrinks m
      exact ih _ (by omega) z (by omega) rfl
    have r := p x s
    have d := diff (Step.right (a:=x) (Step.take (a:=y)))
    have hit (n : Nat) (u : n<g x) :
        ∃ z, g z=n ∧ g (z ⋄ y)≠g (x ⋄ bud y) ∧
          g (z ⋄ bud y)≠g (x ⋄ bud y) ∧ mass z≤h ∧ Step x z := by
      obtain ⟨z,m,t⟩ := option u
      have := shrinks m
      exact ⟨z,t,diff (.both m .take),diff (.left m),by omega,m⟩
    have bound (q : g x≤1) :
        g (x ⋄ bud y)≤(if g x=0 then 0 else 3) := by
      apply upper
      intro w m
      cases m with
      | left k =>
        have := diff k
        have v := child k
        split <;> omega
      | right k => cases k; split <;> omega
      | both k u =>
        cases u
        have := diff k
        have t := shrinks k
        have v := p _ (by first | exact Nat.le_trans (Nat.le_of_lt t) s | omega)
        split <;> omega
    by_cases f : g x=0
    · have := bound (by omega)
      rw [if_pos f] at this
      omega
    obtain ⟨z,o,m,t,lz,sz⟩ := hit 0 (by omega)
    have vz := p z lz
    have wz := child sz
    by_cases f' : g x=1
    · have := bound (by omega)
      rw [if_neg f] at this
      omega
    obtain ⟨v,j,n,k,lv,sv⟩ := hit 1 (by omega)
    have vv := p v lv
    have wv := child sv
    omega

end
end StoneValues.Thin.Wide
