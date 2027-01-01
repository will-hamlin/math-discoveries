import Levels
namespace Nested
set_option maxHeartbeats 1700000

theorem size_ne {a b : Board} (h : a≠[]) (s : a.length=b.length) : b≠[] := by
  intro f;subst b;simp at s;contradiction

/-- A positive removal lowers a tight bound strictly. This direction uses
only that no pile increases, and the quotas are unchanged. -/
theorem Cut.falls {x y : Board} {s : Nat} (g : Cut s x y) :
    lo y≤hi x ∧ (mass y<mass x → lo y<hi x) := by
  induction e : y.length using Nat.strongRecOn generalizing x y s with
  | ind n ih =>
    by_cases h : y=[]
    · subst y;cases g;simp [lo,hi,level,mass]
    obtain ⟨u,v,rfl,w,k⟩ := hit_lo h
    obtain ⟨a,b,rfl,l,t⟩ := g.back
    have q := l.info
    have f := upper a b (size_ne w q.2.1.symm)
    have r := ih v.length (e ▸ smaller w v) t rfl
    rw [q.1] at f
    refine ⟨Nat.le_of_mul_le_mul_right (show lo (u++v)*(cap u+1)≤hi (a++b)*(cap u+1)
      by omega) (by omega),?_⟩
    intro m
    rw [mass_add,mass_add] at m
    apply Classical.byContradiction;intro p
    have := Nat.mul_le_mul_right (cap u+1) (show hi (a++b)≤lo (u++v) by omega)
    omega

/-- The cumulative quota prevents a move from jumping over an integer
level. With unused allowance s, the weaker bound below is inductive. -/
theorem Cut.bounded {x y : Board} {s : Nat} (g : Cut s x y) : lo x≤hi y+s := by
  induction e : x.length using Nat.strongRecOn generalizing x y s with
  | ind n ih =>
    by_cases h : x=[]
    · subst x;simp [lo,level]
    obtain ⟨a,b,rfl,w,k⟩ := hit_lo h
    obtain ⟨u,v,rfl,l,t⟩ := g.split
    have q := l.info
    have f := upper u v (size_ne w q.2.1)
    have r := ih b.length (e ▸ smaller w b) t rfl
    rw [← q.1] at f
    apply Classical.byContradiction;intro p
    have z := Nat.mul_le_mul_right (cap a+1) (show hi (u++v)+s+1≤lo (a++b) by omega)
    rw [Nat.add_mul,Nat.add_mul] at z
    have j := Nat.mul_le_mul_left s (show 1≤cap a+1 by omega)
    omega

theorem interlace {x y : Board} (g : go x y) :
    lo y < hi x ∧ lo x ≤ hi y := by
  exact ⟨g.1.falls.2 g.2,g.1.bounded⟩

theorem zero {x : Board} (g : mass x=0) : hi x=0 ∧ lo x=0 := by
  induction e : x.length using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : x=[]
    · subst x;simp [lo,hi,level]
    obtain ⟨a,b,rfl,w,k⟩ := hit_hi h
    rw [mass_add] at g
    have r := ih b.length (e ▸ smaller w b) (x:=b) (by omega) rfl
    have e0 : hi (a++b)≤0 := by
      by_cases t : hi (a++b)≥1
      · have := Nat.mul_le_mul_right (cap a+1) t;omega
      · omega
    have := adjacent (a++b)
    omega

end Nested
