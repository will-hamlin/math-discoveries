import Sets

/-! Embedding a game so that exiting it costs more than a threshold. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V W : Type} {E : Graph V} {G : Graph W} {f : V → W}
variable {p q : SetOf V} {r : SetOf W} {k : Nat}

def insideImage (f : V → W) (r : SetOf W) := ∀ x, r x → ∃ y, f y=x

structure Embed (E : Graph V) (G : Graph W) (f : V → W) : Prop where
  inj : one f
  edge : ∀ i j, G (f i) (f j) ↔ E i j

theorem Embed.forward (s : Embed E G f) (m : E.Move p q) : G.Move (push f p) (push f q) := by
  constructor
  · rintro _ ⟨i,t,rfl⟩; exact ⟨i,m.1 i t,rfl⟩
  constructor
  · intro eq
    apply m.2.1
    funext i
    exact propext (by rw [←push_at s.inj p i,←push_at s.inj q i,eq])
  · rintro _ ⟨x,a,rfl⟩ b
    obtain ⟨_,i,t,e⟩ := m.2.2 x a (fun h => b ⟨x,h,rfl⟩)
    exact ⟨b,f i,⟨i,t,rfl⟩,(s.edge x i).mpr e⟩

theorem Embed.back (s : Embed E G f) (m : G.Move (push f p) r) (h : insideImage f r) :
    ∃ q, E.Move p q ∧ push f q=r := by
  let q := fun x => r (f x)
  have eq : push f q=r := by
    funext x; apply propext
    constructor
    · rintro ⟨i,t,rfl⟩; exact t
    · intro t
      obtain ⟨i,rfl⟩ := h x t
      exact ⟨i,t,rfl⟩
  refine ⟨q,⟨fun x u => m.1 _ ⟨x,u,rfl⟩,fun a => m.2.1 ?_,?_⟩,eq⟩
  · exact (congrArg (push f) a).trans eq
  · intro x u v
    obtain ⟨_,_,⟨i,b,rfl⟩,e⟩ := m.2.2 _ u (fun w => v ((push_at s.inj p x).mp w))
    exact ⟨v,i,b,(s.edge _ _).mp e⟩

variable [Covered V] [Covered W]

def Expensive (G : Graph W) (f : V → W) (k : Nat) :=
  ∀ p : SetOf V, (∃ x, p x) → ∀ r, G.Move (push f p) r →
    ¬insideImage f r → k<G.score r

theorem Embed.through (s : Embed E G f) (h : Expensive G f k)
    (p : SetOf V) (e : ∃ x, p x) : E.score p=G.score (push f p) ∨
      k<E.score p ∧ k<G.score (push f p) := by
  induction eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have a : G.score (push f p)≤k → E.score p≤G.score (push f p) := by
      intro sm
      apply Nat.le_of_not_gt
      intro gt
      obtain ⟨q,m,t⟩ := (rule _ _).2 _ gt
      have l := ih _ (eq ▸ lowers m) q (by obtain ⟨x,b⟩ := e; exact ⟨x,m.1 x b⟩) rfl
      exact changes (s.forward m) (by omega)
    have b : E.score p≤k → G.score (push f p)≤E.score p := by
      intro sm
      apply Nat.le_of_not_gt
      intro gt
      obtain ⟨r,m,t⟩ := (rule _ _).2 _ gt
      have u : insideImage f r := by
        apply byContradiction; intro no
        have := h p e r m no
        omega
      obtain ⟨q,v,rfl⟩ := s.back m u
      have l := ih _ (eq ▸ lowers v) q (by obtain ⟨x,b⟩ := e; exact ⟨x,v.1 x b⟩) rfl
      exact changes v (by omega)
    omega

theorem Embed.open_at (s : Embed E G f) (h : Expensive G f k)
    (x : V) {j : Nat} (u : j≤k) :
    G.score (single (f x))=j ↔ E.score (single x)=j := by
  have y := s.through h (single x) ⟨x,rfl⟩
  rw [pushed] at y
  omega

end
end StoneValues.Linear
