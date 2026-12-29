import Region

/-! Compose blocks of opening scores by disjoint union. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V W : Type} {G : Graph V} {H : Graph W} {a b c k : Nat}

def union (G : Graph V) (H : Graph W) : Graph (Sum V W)
  | .inl x,.inl y => G x y
  | .inr x,.inr y => H x y
  | _,_ => False

theorem simple_union (g : Simple G) (h : Simple H) : Simple (union G H) := by
  constructor
  · intro x
    cases x with
    | inl i => exact g.1 i
    | inr i => exact h.1 i
  · intro x y; cases x <;> cases y
    · exact g.2 _ _
    · rfl
    · rfl
    · exact h.2 _ _

variable [Covered V] [Covered W]

theorem starts_union (G : Graph V) (H : Graph W) (z : Nat) :
    (union G H).Starts z ↔ G.Starts z ∨ H.Starts z := by
  have a : Embed G (union G H) Sum.inl := ⟨fun i j e => Sum.inl.inj e,fun _ _ => Iff.rfl⟩
  have b : Embed H (union G H) Sum.inr := ⟨fun i j e => Sum.inr.inj e,fun _ _ => Iff.rfl⟩
  have c : Expensive (union G H) Sum.inl z := by
    intro p _ r m no
    apply False.elim; apply no
    intro x d
    cases x with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have u := m.2.2 _ d (by rintro ⟨_,_,e⟩; cases e)
      obtain ⟨_,_,⟨i,_,rfl⟩,e⟩ := u
      exact False.elim e
  have d : Expensive (union G H) Sum.inr z := by
    intro p _ r m no
    apply False.elim; apply no
    intro x e
    cases x with
    | inr j => exact ⟨j,rfl⟩
    | inl j =>
      have u := m.2.2 _ e (by rintro ⟨_,_,e⟩; cases e)
      obtain ⟨_,_,⟨i,_,rfl⟩,f⟩ := u
      exact False.elim f
  constructor
  · rintro ⟨x,e⟩
    cases x with
    | inl i => exact .inl ⟨i,(a.open_at c i (Nat.le_refl z)).mp e⟩
    | inr i => exact .inr ⟨i,(b.open_at d i (Nat.le_refl z)).mp e⟩
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · exact ⟨.inl i,(a.open_at c i (Nat.le_refl z)).mpr e⟩
    · exact ⟨.inr i,(b.open_at d i (Nat.le_refl z)).mpr e⟩

/-- Graphs can be empty or disconnected at this intermediate stage. -/
def Offers (a b k cost : Nat) :=
  ∃ (V : Type) (_ : Covered V) (G : Graph V), Simple G ∧
    3*order V ≤ cost ∧ ¬G.Starts k ∧ ∀ z, a≤z → z<b → G.Starts z

theorem cheaper {low high : Nat} (h : Offers a b k low) (bound : low≤high) :
    Offers a b k high := by
  obtain ⟨V,cv,G,sg,vg,ng,og⟩ := h
  exact ⟨V,cv,G,sg,Nat.le_trans vg bound,ng,og⟩

theorem concat {x y z : Nat} (g : Offers a b k x) (h : Offers b c k y)
    (u : x+y≤z) : Offers a c k z := by
  obtain ⟨V,cv,G,sg,vg,ng,og⟩ := g
  obtain ⟨W,cw,H,sh,vh,nh,oh⟩ := h
  refine ⟨Sum V W,plusCovered,union G H,simple_union sg sh,?_,?_,?_⟩
  · rw [order_plus]; omega
  · intro d; exact ((starts_union G H k).mp d).elim ng nh
  · intro z lo hi
    rw [starts_union]
    by_cases u : z<b
    · exact .inl (og z lo u)
    · exact .inr (oh z (by omega) hi)

theorem few (u : b≤k) (h : b≤224) : Offers 0 b k (672*b) := by
  induction b with
  | zero =>
    exact ⟨Fin 0,finCovered _,clique _,simple_clique _,by rw [order_fin]; omega,
      fun ⟨i,_⟩ => Fin.elim0 i,fun _ _ t => by omega⟩
  | succ b ih =>
    refine concat (ih (by omega) (by omega)) (y:=672) ?_ (by omega)
    refine ⟨Fin (b+1),finCovered _,clique _,simple_clique _,by rw [order_fin]; omega,?_,?_⟩
    · rintro ⟨x,t⟩
      have a := complete x
      rw [order_fin,t] at a; omega
    · intro z _ _
      let i : Fin (b+1) := ⟨0,by omega⟩
      exact ⟨i,by have a := complete i; rw [order_fin] at a; omega⟩

end
end StoneValues.Linear
