import Arena

/-! Pending rooted trees. A turn selects a nonempty subset of visible roots.
The order of the trees only records how they were grouped. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

inductive Wood where
  | empty
  | bud (a : Wood)
  | join (a b : Wood)
open Wood

infixl:65 " ⋄ " => Wood.join

def mass : Wood → Nat
  | empty => 0
  | bud a => mass a + 1
  | a ⋄ b => mass a + mass b

inductive Step : Wood → Wood → Prop where
  | take {a} : Step (bud a) a
  | left {a a' b} : Step a a' → Step (a ⋄ b) (a' ⋄ b)
  | right {a b b'} : Step b b' → Step (a ⋄ b) (a ⋄ b')
  | both {a a' b b'} : Step a a' → Step b b' → Step (a ⋄ b) (a' ⋄ b')

variable {x y z a b c : Wood} {n h k : Nat}

theorem shrinks (m : Step x y) : mass y < mass x := by
  induction m <;> simp only [mass] <;> omega

def play : Arena Wood := ⟨Step,mass,fun m => shrinks m⟩

abbrev g := play.number

theorem law (x : Wood) : Mex (fun n => ∃ y, Step x y ∧ g y=n) (g x) :=
  (play.rating x).1

theorem option (p : n<g x) : ∃ y, Step x y ∧ g y=n := (law x).2 n p

theorem diff (p : Step x y) : g y≠g x := play.different p

theorem upper (p : ∀ y, Step x y → g y≠n) : g x≤n := by
  apply Nat.le_of_not_gt
  intro u
  obtain ⟨y,m,e⟩ := option u
  exact p y m e

theorem bring (p : Step x y) (e : g y=n) : g x≠n :=
  fun a => diff p (e.trans a.symm)

theorem nil_g : g empty=0 := by
  have := upper (x:=empty) (n:=0) (by intro y u; cases u)
  omega

theorem bud_zero : g (bud x)=0 ↔ g x≠0 := by
  constructor
  · intro e v; exact bring .take v e
  · intro v
    have := upper (x:=bud x) (n:=0) (by intro y m; cases m; exact v)
    omega

theorem bud_bound (x : Wood) : g (bud x)≤1 := by
  by_cases h : g x=0
  · apply upper; intro y m; cases m; omega
  · rw [bud_zero.mpr h]; decide

theorem zero (x y : Wood) : g (x ⋄ y)=0 ↔ g x=0 ∧ g y=0 := by
  induction h : mass x + mass y using Nat.strongRecOn generalizing x y with
  | ind l ih =>
    constructor
    · intro e
      by_cases u : g x=0
      · by_cases v : g y=0
        · exact ⟨u,v⟩
        obtain ⟨b,m,f⟩ := option (Nat.pos_of_ne_zero v)
        have := shrinks m
        exact False.elim (bring (.right m) ((ih _ (by show mass x+mass b<l; omega) x b rfl).mpr ⟨u,f⟩) e)
      obtain ⟨a,m,f⟩ := option (Nat.pos_of_ne_zero u)
      have := shrinks m
      by_cases v : g y=0
      · exact False.elim (bring (.left m) ((ih _ (by show mass a+mass y<l; omega) a y rfl).mpr ⟨f,v⟩) e)
      obtain ⟨b,p,r⟩ := option (Nat.pos_of_ne_zero v)
      have := shrinks p
      exact False.elim (bring (.both m p) ((ih _ (by show mass a+mass b<l; omega) a b rfl).mpr ⟨f,r⟩) e)
    · rintro ⟨u,v⟩
      have t : g (x ⋄ y) ≤ 0 := by
        apply upper
        intro w m e
        cases m with
        | left a =>
          have := shrinks a
          exact diff a (((ih _ (by omega) _ _ rfl).mp e).1.trans u.symm)
        | right a =>
          have := shrinks a
          exact diff a (((ih _ (by omega) _ _ rfl).mp e).2.trans v.symm)
        | both a b =>
          have := shrinks a
          have := shrinks b
          exact diff a (((ih _ (by omega) _ _ rfl).mp e).1.trans u.symm)
      omega

end
end StoneValues.Thin.Wide
