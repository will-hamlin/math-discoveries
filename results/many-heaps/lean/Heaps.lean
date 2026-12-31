import Tails

/-! Instantiation on an arbitrary list of ordinary Nim heaps. -/
namespace Many

inductive Take : List Nat → List Nat → Prop
  | here {x y u} : y<x → Take (x::u) (y::u)
  | later {x u v} : Take u v → Take (x::u) (x::v)

def heaps : Arena (List Nat) where
  depth := List.sum
  turn := Take
  down := by
    intro x y h
    induction h with
    | here l => simp only [List.sum_cons]; omega
    | later _ ih => simp only [List.sum_cons]; omega
  longest := by
    intro x
    induction x with
    | nil => simp
    | cons b u ih =>
      intro l
      rw [List.sum_cons] at l
      by_cases p : b=0
      · obtain ⟨v,h,t⟩ := ih (by omega)
        exact ⟨b::v,.later h,by simp [p,t]⟩
      · exact ⟨(b-1)::u,.here (by omega),by simp only [List.sum_cons]; omega⟩

def clock (S M L : Nat) := L^(S+cap S)*M

theorem heaps_full (u : List Nat) {a : Nat} (h : cap u.sum ≤ a) (c : Nat) :
    F heaps a u c = a + u.sum + c := full (R:=heaps) (x:=u) h c

theorem answer {S M k L : Nat} (pw : M=2^k) (big : S<M)
    (mult : ∀ d, 0<d → d≤S → d ∣ L)
    (u : List Nat) (small : u.sum≤S) (a c : Nat)
    (large : onset S M L (S+cap S) ≤ c) (t : Nat) :
    F heaps a u (c+t*clock S M L) = F heaps a u c + t*clock S M L := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := universal (R:=heaps) (x:=u) pw big mult small a
      (c+t*clock S M L) (Nat.le_trans large (Nat.le_add_right _ _))
    change F heaps a u (c+t*clock S M L+clock S M L) =
      F heaps a u (c+t*clock S M L)+clock S M L at h
    rw [Nat.succ_mul,← Nat.add_assoc,h,ih,Nat.add_assoc]

end Many
