import Front

/-! A set of free choices determines the entire value if every move
that uses another site gives a value strictly above its size. -/
namespace StoneValues.Graph
noncomputable section
variable {V : Type} {E : Graph V} {p q : SetOf V}

theorem forced {x : V} (a : E.Ready p x)
    (only : ∀ y, E.Ready p y → y=x) :
    ∀ q, E.Move p q ↔ q=take p (single x) := by
  intro q
  constructor
  · intro m
    obtain ⟨z,b,w⟩ := step_exists m
    have f := only z (m.2.2 z b w)
    subst z
    funext v
    apply propext
    constructor
    · intro h
      by_cases i : p v
      · exact .inl i
      · exact .inr (only v (m.2.2 v h i))
    · rintro (u|l)
      · exact m.1 v u
      · exact (show v=x from l) ▸ b
  · rintro rfl
    exact can (a:=single x) (by rintro y (l : y=x); subst y; exact a) ⟨x,rfl⟩

variable [Covered V]

theorem one_choice {x : V} (a : E.Ready p x) (only : ∀ y, E.Ready p y → y=x) :
    E.score p=if E.score (take p (single x))=0 then 1 else 0 := by
  let q := take p (single x)
  have m : E.Move p q := (forced a only _).mpr rfl
  have eq (z : Nat) : E.Reach p z ↔ E.score q=z := by
    constructor
    · rintro ⟨r,t,e⟩
      have h : r=q := (forced a only _).mp t
      exact h ▸ e
    · exact fun e => ⟨q,m,e⟩
  apply (rule E p).unique
  change Mex _ (if E.score q=0 then _ else _)
  split
  · next h => exact ⟨fun r => by have := (eq _).mp r; omega,
      fun z l => (eq _).mpr (by omega)⟩
  · next h => exact ⟨fun r => h ((eq _).mp r),fun _ l => by omega⟩

theorem quiet (E : Graph V) (p a : SetOf V) (f : sub a (E.Free p))
    (high : ∀ q, E.Move p q → ¬sub (fresh p q) a → size a<E.score q) :
    E.score p=size a := by
  induction eq : size a using Nat.strongRecOn generalizing p a with
  | ind n ih =>
    have l := close f
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro t
    obtain ⟨q,m,e⟩ := (rule E p).2 n t
    have u : sub (fresh p q) a := Classical.byContradiction
      (fun h => by have := high q m h; omega)
    let b := fun x => a x ∧ ¬q x
    have bfree : sub b (E.Free q) := fun x h => keep m.1 (f x h.1) h.2
    obtain ⟨y,d,w⟩ := step_exists m
    have lt : size b<size a :=
      strict (fun _ r => r.1) (x:=y) (fun z => z.2 d) (u y ⟨d,w⟩)
    have later : ∀ r, E.Move q r → ¬sub (fresh q r) b → size b<E.score r := by
      intro r s no
      have h := combine m (fun v j => f _ (u v j)) s
      have k : ¬sub (fresh p r) a := by
        intro k
        exact no (fun v j => ⟨k _ ⟨j.1,fun z => j.2 (m.1 _ z)⟩,j.2⟩)
      exact Nat.lt_trans lt (high r h k)
    have v := ih (size b) (by omega) q b bfree later rfl
    omega

end
end StoneValues.Graph
