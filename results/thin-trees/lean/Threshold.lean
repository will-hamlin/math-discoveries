import Twice

/-! No uniform shortening of the height bound is possible, even by one. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

namespace Arena

theorem too_short {X : Type} (G : Arena X) (x : X) (e : G.number x=G.height x)
    {n : Nat} (a : n<G.height x) : G.row x n < 2*G.number x := by
  have := G.row_bound x n; omega

def heap : Arena Nat where
  height n := n
  move n m := m<n
  down := id

theorem heap_value (n : Nat) : heap.number n=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply (heap.rating _).1.unique
    constructor
    · rintro ⟨m,s,u⟩
      have h : m<n := s
      have := ih m h
      omega
    · exact fun j a => ⟨j,a,ih j a⟩

theorem best_possible (h n : Nat) (a : n<h) :
    heap.height h=h ∧ heap.row h n < 2*heap.number h ∧
    heap.row h h=2*h ∧ heap.row h (h+1)=2*h+1 :=
  ⟨rfl,heap.too_short h (heap_value h) a,heap.full h (heap_value h)⟩

end Arena

end
end StoneValues.Thin
