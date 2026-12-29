import Period
import StartList

/-! Audit the semantics of a verified automaton in terms of the game
rule, without the internal search states or their encoding. -/
namespace Chain
variable {g : Graph} {a : Machine}

theorem rules (xs : List Nat) : Losing g xs ↔
    ∀ ys, OldNeighbors g 0 xs ys → xs ≠ ys → ¬ Losing g ys := by
  rw [Losing]
  simp only [Move,vertex_rule,and_imp]

theorem reachable (k : Kernel a.g (a.yes 0)) {xs : List Nat} (h : Reach a.g xs) :
    Losing a.g xs ↔ a.fin (a.read 0 xs) = true := k.correct h.interval

theorem all_replies (k : Kernel a.g (a.yes 0)) {xs : List Nat} (h : Reach a.g xs) :
    ¬ Losing a.g xs ↔ ∃ ys, OldNeighbors a.g 0 xs ys ∧ xs ≠ ys ∧
      a.fin (a.read 0 ys) = true := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro he
    apply hn
    rw [rules]
    intro ys ho hd hl
    have hm : Move a.g xs ys := ⟨vertex_rule.mpr ho,hd⟩
    exact he ⟨ys,ho,hd,(reachable k (h.later hm)).mp hl⟩
  · rintro ⟨ys,ho,hd,hf⟩ hl
    have hm : Move a.g xs ys := ⟨vertex_rule.mpr ho,hd⟩
    exact (rules xs).mp hl ys ho hd ((reachable k (h.later hm)).mpr hf)

#print axioms rules
#print axioms reachable
#print axioms all_replies
#print axioms start_list

end Chain
