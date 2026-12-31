import Question

namespace Six

/-- Only the input total has a prescribed remainder. -/
def onInputs (j : Nat) (y : Board) : Prop :=
  ∀ x : Board, sorted x → total x % 3 = j → (losing x ↔ losing (add x y))

def extraCone (y : Board) : Prop :=
  ∃ r v w : Nat, y = ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w+2⟩

def AllThree : Prop :=
  ∀ y : Board, sorted y →
    (onInputs 0 y ↔ cone y) ∧
    (onInputs 1 y ↔ cone y ∨ extraCone y) ∧
    (onInputs 2 y ↔ uniform y)

end Six
