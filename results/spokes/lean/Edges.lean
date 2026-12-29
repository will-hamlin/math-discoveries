import Leaves
import Budget

/-! Edge-count bounds that do not depend on how the starting mask is numbered. -/
namespace Spokes.Leaves

noncomputable def card (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => card P n + (if @decide (P n) (Classical.propDecidable _) then 1 else 0)

variable {P Q : Nat → Prop} {e x : Nat}

theorem mono (f : ∀ x, P x → Q x) (e : Nat) : card P e≤card Q e := by
  induction e with
  | zero => simp [card]
  | succ e ih =>
    rw [card,card]
    classical
    simp only [decide_eq_true_eq]
    split <;> split <;> first | omega | (next p q => exact False.elim (q (f _ p)))

theorem strict (f : ∀ x, P x → Q x) (h : x<e) (q : Q x) (p : ¬P x) :
    card P e<card Q e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rw [card,card]
    classical
    simp only [decide_eq_true_eq]
    by_cases l : x=e
    · subst x
      have a := mono f e
      rw [if_pos q,if_neg p]
      omega
    · have a := ih (by omega)
      split <;> split <;> first | omega | (next b c => exact False.elim (c (f _ b)))

theorem limit (P : Nat → Prop) (e : Nat) : card P e≤e := by
  induction e with
  | zero => simp [card]
  | succ e ih => rw [card]; split <;> omega

variable {I : Incidence} {r i j : Nat}

noncomputable def live (e i : Nat) := card (fun x => i.testBit x=true) e
noncomputable def away (I : Incidence) (r e i : Nat) :=
  card (fun x => i.testBit x=true ∧ ¬I r x) e

theorem contained (h : j &&& i=j) (x : Nat) (a : j.testBit x=true) : i.testBit x=true := by
  have b := congrArg (fun n : Nat => n.testBit x) h
  simp only [Nat.testBit_and,a,Bool.true_and] at b
  exact b

theorem before (l : i<2^e) (b : i.testBit x=true) : x<e := by
  apply Nat.lt_of_not_ge
  intro a
  have h : i<2^x := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) a)
  exact Bool.noConfusion (b.symm.trans (Nat.testBit_lt_two_pow h))

theorem edge_height (I : Incidence) (r : Nat) (h : i<2^e) :
    Height (rules I r) i (live e) := by
  intro u hu v hv a
  have sub := a.1
  have diff : ∃ x, u.testBit x=true ∧ v.testBit x=false := by
    apply Classical.byContradiction
    intro no
    apply Nat.ne_of_lt hv
    apply Nat.eq_of_testBit_eq
    intro x
    have t := contained sub x
    cases m : v.testBit x <;> cases n : u.testBit x
    · rfl
    · exact False.elim (no ⟨x,n,m⟩)
    · exact t m |>.symm.trans n
    · rfl
  obtain ⟨x,q,p⟩ := diff
  exact strict (P:=fun x => v.testBit x=true) (Q:=fun x => u.testBit x=true)
    (contained sub) (before (by omega : u<2^e) q) q (by simp [p])

theorem edge_cost (I : Incidence) (r : Nat) (h : i<2^e) :
    Cost (rules I r) i (away I r e) := by
  intro u hu v _ a nu
  have diff : ∃ x, u.testBit x=true ∧ v.testBit x=false ∧ ¬I r x := by
    apply Classical.byContradiction
    intro no
    apply nu
    intro x f g
    exact Classical.byContradiction (fun q => no ⟨x,f,g,q⟩)
  obtain ⟨x,q,p,n⟩ := diff
  exact strict (P:=fun x => v.testBit x=true ∧ ¬I r x)
    (Q:=fun x => u.testBit x=true ∧ ¬I r x)
    (fun x b => ⟨contained a.1 x b.1,b.2⟩) (before (by omega : u<2^e) q)
    ⟨q,n⟩ (by simp [p])

theorem range (I : Incidence) (r : Nat) (h : i<2^e) (s : Nat) :
    s≤G I r i s+away I r e i ∧ G I r i s≤s+live e i :=
  ⟨at_least (correct _ i) (edge_cost I r h) (by omega : i≤i) s,
   at_most (correct _ i) (edge_height I r h) (by omega : i≤i) s⟩

/-- Uniform on every submask numbered with e bits. -/
theorem all_graphs (I : Incidence) (r e : Nat) :
    ∃ a p, 0<p ∧ a+p≤e+2^((2^e)*(2*e)) ∧
      ∀ s, a≤s → ∀ i, i<2^e → G I r i (s+p)=G I r i s+p := by
  have pos : 0<2^e := Nat.pow_pos (by decide)
  have b : Uniform (G I r) (2^e-1) e e := by
    intro i hi s
    have u := range I r (show i<2^e by omega) s
    have l : live e i≤e := limit _ _
    have t : away I r e i≤e := limit _ _
    omega
  obtain ⟨a,p,l,t,u⟩ := with_bounds (correct (rules I r) (2^e-1)) b
  rw [show 2^e-1+1=2^e by omega, show e+e=2*e by omega] at t
  exact ⟨a,p,l,t,fun s h i hi => u s h i (by omega)⟩

end Spokes.Leaves
