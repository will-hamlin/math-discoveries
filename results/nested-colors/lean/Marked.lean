import Compression
namespace Nested.Side
open Seven.Clock
set_option maxHeartbeats 2100000

theorem good_iff {k : Nat} {f : Trio → Nat} (q : Good k f) (x : Trio) (s : Nat)
    (b : Box k x) (t : s≤4) : D k x s%2=0 ↔ f x=s := by
  induction e : total x+s using Nat.strongRecOn generalizing x s with
  | ind n ih =>
    have a := q x b
    have law : Rule (fun j => ∃ z,side k (x,s) z ∧ D k z.1 z.2=j) (D k x s) :=
      rule (side k) size (smaller k) (x,s)
    constructor
    · intro h
      apply Classical.byContradiction;intro ne
      by_cases u : s<f x
      · obtain ⟨y,m,d⟩ := a.2 s t u
        have v : total y+s<n := by unfold Step at m;omega
        have l := (ih _ v y s (closed b m) t rfl).mpr d
        have r := law.delay h _ ⟨(y,s),.inl ⟨m,rfl⟩,rfl⟩
        change D k y s%2=1 ∧ _ at r
        omega
      · have l := (ih (total x+f x) (by omega) x (f x) b (by omega) rfl).mpr rfl
        have r := law.delay h _ ⟨(x,f x),.inr ⟨rfl,show f x<s by omega⟩,rfl⟩
        change D k x (f x)%2=1 ∧ _ at r
        omega
    · intro w
      by_cases h : D k x s%2=0
      · exact h
      obtain ⟨_,⟨⟨y,u⟩,m,rfl⟩,j⟩ := law.next (by omega)
      change D k x s=D k y u+1 at j
      have v := smaller k _ _ m
      change total y+u<total x+s at v
      change (Step k x y ∧ s=u) ∨ (x=y ∧ u<s) at m
      rcases m with ⟨l,rfl⟩|⟨rfl,l⟩
      · have b0 := (ih (total y+s) (by omega) y s (closed b l) t rfl).mp (by omega)
        exact False.elim (a.1 (by omega) y l (by omega))
      · have b0 := (ih (total x+u) (by omega) x u b (by omega) rfl).mp (by omega)
        omega

end Nested.Side
