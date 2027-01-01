import Rows
import Mirror

namespace Pass.Nim
open Seven.Clock
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem closed_rows : rows.all (fun x => (List.range 4).all (fun k =>
    decide (mass (k::x)≤4 → k::x ∈ rows)))=true := by decide +kernel

theorem small {x : Piles} (h : mass x ≤ 4) : x∈rows := by
  induction x with
  | nil => decide
  | cons k x ih =>
    have m := h
    simp only [mass] at m
    have q := List.all_eq_true.mp closed_rows x (ih (by omega))
    have p := List.all_eq_true.mp q k (List.mem_range.mpr (by omega))
    exact of_decide_eq_true p h

theorem closed_moves : rows.all (fun x => (one x ++ two x).all
    (fun y => decide (y ∈ rows)))=true := by decide +kernel

theorem in_rows {x : Piles} (e : x ∈ rows) {p q : Nat} {z : State} (l : z∈near x p q) :
    z.1 ∈ rows := by
  have f : z.1=x ∨ z.1∈one x ++ two x := by
    cases p <;> cases q <;> simp [near] at l ⊢ <;> grind (splits := 24)
  rcases f with f|f
  · exact f.symm ▸ e
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp closed_moves x e) _ f)

theorem checked (x : Piles) (p q : Nat) (hx : x∈rows) (hp : p≤6) (hq : q≤11) :
    face x p q=tab x p q := by
  induction e : mass x+p+q using Nat.strongRecOn generalizing x p q with
  | ind r ih =>
    have h := List.all_eq_true.mp all_rows x hx
    unfold valid at h
    have u := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
    have g := List.all_eq_true.mp u q (List.mem_range.mpr (by omega))
    have ok : ∀ z ∈ near x p q,val z=entry z := by
      intro z l
      obtain ⟨_,a,b,_,_,w⟩ := below l
      exact ih _ (show mass z.1+z.2.1+z.2.2<r by omega) z.1 z.2.1 z.2.2 (in_rows hx l) (by omega) (by omega) rfl
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
      List.all_eq_true] at g
    apply rule_eq (near_law _ _ _)
    constructor
    · intro a
      rcases g.1 with g|⟨z,l,v⟩
      · omega
      · exact ⟨_,⟨z,l,ok z l⟩,v⟩
    · rintro a j ⟨z,l,rfl⟩
      have c := g.2 z l
      rw [ok z l]
      simpa [a] using c
    · rintro a j ⟨z,l,rfl⟩ k
      have c := g.2 z l
      rw [ok z l] at k ⊢
      simpa [a,k] using c

end Pass.Nim
