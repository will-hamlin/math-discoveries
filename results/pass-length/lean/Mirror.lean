import Face

namespace Pass.Nim
open Seven.Clock
set_option maxHeartbeats 1200000

theorem mirror (x : Piles) (p q : Nat) : face x p q=face x q p := by
  induction eq : mass x+p+q using Nat.strongRecOn generalizing x p q with
  | ind r ih =>
    have half : ∀ a b, mass x+a+b=r → ∀ j, options x a b j → options x b a j := by
      rintro a b k j ⟨⟨w,t,u⟩,l,rfl⟩
      have f := (below l).2.2.2.2.2
      change mass w+t+u<mass x+a+b at f
      exact ⟨_,flip_mem l,(ih _ (by omega) w t u rfl).symm⟩
    have e : options x p q=options x q p := by
      funext j; apply propext
      exact ⟨half p q eq j,half q p (by omega) j⟩
    have z := near_law x p q
    rw [e] at z
    exact rule_eq z (near_law x q p)

theorem plus_four {p g : Nat → Prop} {r : Nat} (h : Rule p r)
    (ne : ∃ j,p j) (t : ∀ j, g j ↔ ∃ k,p k ∧ k+4=j) : Rule g (r+4) := by
  obtain ⟨k,z,rk⟩ := chosen h ne
  constructor
  · intro _
    exact ⟨_,(t _).mpr ⟨k,z.1,rfl⟩,by omega⟩
  · intro e j m
    obtain ⟨i,l,rfl⟩ := (t _).mp m
    have := h.delay (by omega) i l
    omega
  · intro e j m b
    obtain ⟨i,l,rfl⟩ := (t _).mp m
    have := h.hurry (by omega) i l (by omega)
    omega

def Diag (x : Piles) (p q : Nat) := face x (p+2) (q+2)=face x p q+4

theorem diagonal_step (x : Piles) (p q : Nat) (u : 0<p) (v : 0<q)
    (ih : ∀ z ∈ near x p q, Diag z.1 z.2.1 z.2.2) : Diag x p q := by
  have n : ∃ j,options x p q j := by
    exact ⟨_,(x,p-1,q),by simp [near,u],rfl⟩
  apply rule_eq (near_law _ _ _)
  apply plus_four (near_law x p q) n
  intro j
  unfold options
  rw [bump_near x p q u v]
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨w,r,rfl⟩ := List.mem_map.mp h
    exact ⟨_,⟨w,r,rfl⟩,(ih w r).symm⟩
  · rintro ⟨k,⟨w,r,rfl⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨w,r,rfl⟩,ih w r⟩

end Pass.Nim
