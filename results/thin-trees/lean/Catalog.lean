import Shape
import Certificate

/-! Read an initial value from the verified opening scores. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {n w k : Nat} {g : Rows n} {B : Book w}

def catalog (B : Book w) (n k : Nat) :=
  (∀ i : Fin n, 0<find B (2^i.val) ∧ find B (2^i.val)≠k+1) ∧
    ∀ j : Fin k, ∃ i : Fin n, find B (2^i.val)=j.val+1

theorem realized (v : Checks g B) (u : catalog B n k) : (board g).value=k := by
  apply (opening _).unique
  constructor
  · rintro ⟨i,e⟩
    have t := u.1 i
    have b := start v i t.1
    omega
  · intro j l
    obtain ⟨i,m⟩ := u.2 ⟨j,l⟩
    dsimp at m
    exact ⟨i,(start v i (u.1 i).1).trans (by omega)⟩

def Achieves (k : Nat) := ∃ (n : Nat) (g : Rows n),
  Tree (board g) ∧ Bounded (board g) 3 ∧ (board g).value=k

theorem done (p : Pattern g) (v : Checks g B) (u : catalog B n k) : Achieves k :=
  ⟨n,g,(shape p).1,(shape p).2,realized v u⟩

end
end StoneValues.Thin
