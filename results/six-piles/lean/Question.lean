import Goal

namespace Six

def add (x y : Board) : Board :=
  ⟨x.w+y.w,x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩

def preserves (j : Nat) (y : Board) : Prop :=
  total y % 3 = 0 ∧
  ∀ x : Board, sorted x → total x % 3 = j → (losing x ↔ losing (add x y))

def universal (y : Board) : Prop :=
  ∀ x : Board, sorted x → (losing x ↔ losing (add x y))

def cone (y : Board) : Prop :=
  ∃ r v w : Nat, y = ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w⟩

def uniform (y : Board) : Prop := ∃ r : Nat, y = ⟨r,r,r,r,r,r⟩

def SliceClassification : Prop :=
  ∀ j : Nat, j ≤ 1 → ∀ y : Board, sorted y → (preserves j y ↔ cone y)

def GlobalClassification : Prop :=
  ∀ y : Board, sorted y → (universal y ↔ uniform y)

end Six
