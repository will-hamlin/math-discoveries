import Swap
import Module

/-! Count distinct opening scores by specifying how many neighbors were taken from each group. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {P Q R B : SetOf V} {gs : List (SetOf V)}

def hits (B P : SetOf V) := size (meet B P)
def cap : List (SetOf V) → Nat
  | [] => 1
  | B::l => (1+size B)*cap l
def digit (P : SetOf V) : List (SetOf V) → Nat
  | [] => 0
  | B::l => hits B P+(1+size B)*digit P l

theorem under (B P : SetOf V) : hits B P<1+size B := by
  have a : size (meet B P)≤size B := monotone (fun _ t => t.1)
  unfold hits; omega

theorem digits (P : SetOf V) (gs : List (SetOf V)) : digit P gs<cap gs := by
  induction gs with
  | nil => exact Nat.zero_lt_succ _
  | cons B l ih =>
    rw [digit,cap]
    have e := Nat.mul_le_mul_left (1+size B) ih
    rw [Nat.mul_succ] at e
    have := under B P
    omega

theorem counts (h : digit P gs=digit Q gs) : ∀ B, B ∈ gs → hits B P=hits B Q := by
  induction gs with
  | nil => simp
  | cons B l ih =>
    simp only [digit] at h
    have eq := congrArg (· % (1+size B)) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (under B P),Nat.mod_eq_of_lt (under B Q)] at eq
    have d : digit P l=digit Q l := by
      rw [eq] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<1+size B) (Nat.add_left_cancel h)
    intro b m
    rcases List.mem_cons.mp m with rfl|r
    · exact eq
    · exact ih d b r

theorem exchangeable {x : V} (t : B x) (a : P x) (b : ¬Q x) (e : hits B P=hits B Q) :
    ∃ y, B y ∧ Q y ∧ ¬P y := by
  apply byContradiction; intro no
  have s : sub (meet B Q) (meet B P) :=
    fun y u => ⟨u.1,byContradiction (fun n => no ⟨y,u.1,u.2,n⟩)⟩
  have d := strict s (x:=x) (fun u => b u.2) ⟨t,a⟩
  exact Nat.ne_of_lt d e.symm

namespace Roots
variable {F : Roots V} {o i j : V}

def nbr (F : Roots V) (o : V) := fun x => F.edges x o
def play (F : Roots V) (o : V) (P : SetOf V) := F.edges.score (take (single o) P)

structure Classes (F : Roots V) (o : V) (gs : List (SetOf V)) : Prop where
  covers : ∀ x, F.nbr o x → ∃ B, B ∈ gs ∧ B x
  swappable : ∀ B, B ∈ gs → ∀ i j, B i → B j → i≠j →
    F.Match o i j ∧ ∀ C, C ∈ gs → (C i ↔ C j)

theorem Match.change (h : F.Match o i j) (p : sub P (F.nbr o))
    (a : P i) (b : ¬P j) :
    F.play o (fun v => (P v ∧ v≠i) ∨ v=j)=F.play o P := by
  have e : take (single o) (fun v => (P v ∧ v≠i) ∨ v=j)=
      push (F.exchange i j) (take (single o) P) := by
    funext x; apply propext
    constructor
    · rintro (g|⟨t,n⟩|g)
      · exact ⟨o,.inl rfl,(h.fixed o (Nat.le_refl _)).trans (Eq.symm g)⟩
      · exact ⟨x,.inr t,h.around (p x t) n (fun eq => b (eq ▸ t))⟩
      · exact ⟨i,.inr a,(F.ex_i i j).trans g.symm⟩
    · rintro ⟨y,(g|t),rfl⟩
      · exact .inl ((congrArg (F.exchange i j) (show y=o from g)).trans (h.fixed o (Nat.le_refl _)))
      · by_cases r : y=i
        · subst y; exact .inr (.inr (F.ex_i _ _))
        · rw [h.around (p y t) r (fun eq => b (eq ▸ t))]
          exact .inr (.inl ⟨t,r⟩)
  unfold play
  rw [e]
  exact h.preserves _ ⟨o,.inl rfl⟩

end Roots

end
end StoneValues.Linear.Wood
