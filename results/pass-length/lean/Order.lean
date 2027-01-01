import Choice
namespace Pass
open Seven.Clock
set_option maxHeartbeats 900000

def beats (a b : Nat) : Prop :=
  (a%2=0 ∧ (b%2=1 ∨ a≤b)) ∨ (a%2=1 ∧ b%2=1 ∧ b≤a)

theorem refl (a : Nat) : beats a a := by unfold beats; omega
theorem trans {a b c : Nat} (h : beats a b) (g : beats b c) : beats a c := by
  unfold beats at *; omega
theorem shift {a b : Nat} (h : beats a b) : beats (a+2) (b+2) := by
  unfold beats at *; omega
theorem eq_or (a b : Nat) : better a b=a ∨ better a b=b := by
  have := (better_iff _ _ _).mp (Eq.refl (better a b)); omega
theorem wins (a b : Nat) : beats (better a b) a ∧ beats (better a b) b := by
  have := (better_iff _ _ _).mp (Eq.refl (better a b))
  unfold beats; omega

def Best (p : Nat → Prop) (k : Nat) := p k ∧ ∀ j, p j → beats k j

theorem chosen {p : Nat → Prop} {r : Nat} (g : Rule p r) (ne : ∃ j, p j) :
    ∃ k, Best p k ∧ r=k+1 := by
  have positive : 0<r := by
    obtain ⟨j,t⟩ := ne
    apply Nat.pos_of_ne_zero
    intro h
    have := g.delay (by omega) j t
    omega
  obtain ⟨k,q,e⟩ := g.next positive
  refine ⟨k,⟨q,?_⟩,e⟩
  intro j u
  unfold beats
  by_cases a : r%2=0
  · have := g.delay a j u; omega
  · by_cases b : j%2=0
    · have := g.hurry (by omega) j u b; omega
    · omega

theorem best_eq {p : Nat → Prop} {r k : Nat} (g : Rule p r) (h : Best p k) : r=k+1 := by
  obtain ⟨j,a,e⟩ := chosen g ⟨k,h.1⟩
  have := a.2 _ h.1
  have := h.2 _ a.1
  unfold beats at *; omega

theorem rule_eq {p : Nat → Prop} {r k : Nat} (g : Rule p r) (h : Rule p k) : r=k := by
  by_cases t : ∃ j,p j
  · obtain ⟨j,a,e⟩ := chosen h t
    exact (best_eq g a).trans e.symm
  have n : ¬0<r := fun u => by obtain ⟨j,a,_⟩ := g.next u; exact t ⟨j,a⟩
  have m : ¬0<k := fun u => by obtain ⟨j,a,_⟩ := h.next u; exact t ⟨j,a⟩
  omega

theorem pickBest {p : Nat → Prop} (ne : ∃ j, p j)
    (bd : ∃ b, ∀ j,p j → j<b) : ∃ k, Best p k := by
  obtain ⟨b,lb⟩ := bd
  obtain ⟨r,_,g⟩ := pick_exists b p lb
  obtain ⟨k,h,_⟩ := chosen g ne
  exact ⟨k,h⟩

end Pass
