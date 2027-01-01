import Cover
namespace Caps.Check
open Pass Seven.Clock
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

abbrev Certificate (k : Nat) := (rows k).all (valid k)=true

theorem checked {k : Nat} (hk : k=3 ∨ k=4) (cert : Certificate k) (x : Board) (p q : Nat)
    (hx : x∈rows k) (hp : p≤5) (hq : q≤5) :
    L k (p::q::x)=cell k x p q := by
  induction e : x.sum+p+q using Nat.strongRecOn generalizing x p q with
  | ind r ih =>
    have h := List.all_eq_true.mp cert x hx
    unfold valid at h
    have u := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
    have g := List.all_eq_true.mp u q (List.mem_range.mpr (by omega))
    have ok : ∀ z ∈ children k x p q,valueAt k z=entry k z := by
      intro z l
      obtain ⟨y,t,a,b,f,al,au,bl,bu,lo,hi,rfl⟩ := child_iff.mp l
      have s := f.sum
      have c := canon_size y
      have j := List.all_eq_true.mp (closed_moves k hk) x hx
      have m := List.all_eq_true.mp j (canon y,t) (allowed.mpr ⟨y,f,rfl⟩)
      exact ih _ (show (canon y).sum+(p-a)+(q-b)<r by omega) (canon y) (p-a) (q-b)
        (of_decide_eq_true m) (by omega) (by omega) rfl
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
      List.all_eq_true] at g
    apply rule_eq (moves k _ _ _)
    constructor
    · intro a
      rcases g.1 with g|⟨z,l,v⟩
      · omega
      · exact ⟨_,⟨z,l,ok z l⟩,v⟩
    · rintro a j ⟨z,l,rfl⟩
      have c := g.2 z l
      rw [ok z l]
      simpa [a] using c
    · rintro a j ⟨z,l,rfl⟩ b
      have c := g.2 z l
      rw [ok z l] at b ⊢
      simpa [a,b] using c

end Caps.Check
