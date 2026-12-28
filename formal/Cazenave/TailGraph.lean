import Cazenave.Blocks

/-! Each branch is numbered inwards. Level 0 is the tip, level m+1
is inside the clique. Level m+2 in the numeric recursion gives its order. -/
namespace CliqueTails
open SimpleGraph Finset Real RandicGap DiameterQuestion
open scoped Classical
noncomputable section

def sizes (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i+2 => q^2 * (sizes q i)^2 * sizes q (i+1)

variable {q m : ℕ}

theorem size_pos (hq : 2 ≤ q) : ∀ i, 0 < sizes q i
  | 0 => by simp [sizes]
  | 1 => by simp [sizes]
  | i+2 => by
    rw [sizes]
    have ha := size_pos hq i
    have hb := size_pos hq (i+1)
    have hp : 0 < q := by omega
    positivity

theorem room (hq : 2 ≤ q) (m : ℕ) : 2*sizes q (m+1) < sizes q (m+2) := by
  rw [sizes]
  have h1 : 2 < q^2 := by nlinarith
  have h2 : 1 ≤ (sizes q m)^2 := Nat.one_le_pow _ _ (size_pos hq m)
  exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ h2))
    (size_pos hq (m+1))

abbrev Cell (m : ℕ) := Option (Bool × Fin (m+2))
abbrev Cut (m : ℕ) := Bool × Fin (m+1)

def width (q : ℕ) : Cell m → ℕ
  | none => sizes q (m+2) - 2*sizes q (m+1)
  | some (_,i) => sizes q i.val

abbrev Point (q m : ℕ) := (c : Cell m) × Fin (width q c)

def zone (q : ℕ) (c : Cell m) : Finset (Point q m) :=
  univ.filter fun x ↦ x.1 = c

@[simp] theorem in_zone {x : Point q m} {c : Cell m} : x ∈ zone q c ↔ x.1 = c := by
  simp [zone]

@[simp] theorem zone_card (c : Cell m) : (zone q c).card = width q c := by
  let f : Fin (width q c) → Point q m := fun j ↦ ⟨c,j⟩
  have he : zone q c = univ.image f := by
    ext x
    obtain ⟨d,j⟩ := x
    constructor
    · intro h
      have eh : d = c := in_zone.mp h
      subst d
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro h
      obtain ⟨a,_,ha⟩ := mem_image.mp h
      exact in_zone.mpr (congrArg Sigma.fst ha.symm)
  have hj : Function.Injective f := by
    intro i j h
    simpa [f] using h
  rw [he,card_image_of_injective _ hj,card_univ,Fintype.card_fin]

def anchor (m : ℕ) (b : Bool) : Cell m := some (b,Fin.last (m+1))

def center (q m : ℕ) : Finset (Point q m) :=
  zone q none ∪ (zone q (anchor m false) ∪ zone q (anchor m true))

theorem center_card (hq : 2 ≤ q) (m : ℕ) : (center q m).card = sizes q (m+2) := by
  have ha : Disjoint (zone q (anchor m false)) (zone q (anchor m true)) := by
    rw [Finset.disjoint_left]
    simp [anchor]
    intro x hx
    simp [hx]
  have hb : Disjoint (zone q (none : Cell m))
      (zone q (anchor m false) ∪ zone q (anchor m true)) := by
    rw [Finset.disjoint_left]
    simp [anchor]
    intro x hx
    simp [hx]
  rw [center,card_union_of_disjoint hb,card_union_of_disjoint ha]
  simp only [zone_card,width,anchor,Fin.val_last]
  have := room hq m
  omega

def lower (q : ℕ) (i : Cut m) := zone q (some (i.1,i.2.castSucc) : Cell m)
def upper (q : ℕ) (i : Cut m) := zone q (some (i.1,i.2.succ) : Cell m)

theorem lower_card (q : ℕ) (i : Cut m) : (lower q i).card = sizes q i.2.val := by
  rw [lower,zone_card]
  rfl

theorem upper_card (q : ℕ) (i : Cut m) : (upper q i).card = sizes q (i.2.val+1) := by
  rw [upper,zone_card]
  rfl

theorem separate {u v : Point q m} {i : Cut m}
    (hu : u ∈ lower q i) (hv : v ∈ upper q i) : u ≠ v := by
  intro h
  subst v
  have eq := (in_zone.mp hu).symm.trans (in_zone.mp hv)
  have e := congrArg (fun z : Bool × Fin (m+2) ↦ z.2.val) (Option.some.inj eq)
  simp at e

def tails (q m : ℕ) : SimpleGraph (Point q m) where
  Adj u v := (u ≠ v ∧ u ∈ center q m ∧ v ∈ center q m) ∨
    ∃ i : Cut m, (u ∈ lower q i ∧ v ∈ upper q i) ∨ (v ∈ lower q i ∧ u ∈ upper q i)
  symm := by
    constructor
    intro u v h
    rcases h with ⟨a,b,c⟩ | ⟨i,h⟩
    · exact Or.inl ⟨a.symm,c,b⟩
    · exact Or.inr ⟨i,h.symm⟩
  loopless := by
    constructor
    intro u h
    rcases h with ⟨a,_⟩ | ⟨i,h|h⟩
    · exact a rfl
    · exact separate h.1 h.2 rfl
    · exact separate h.1 h.2 rfl

theorem dense (q m : ℕ) : Dense (tails q m) (center q m) :=
  fun _ hu _ hv e ↦ Or.inl ⟨e,hu,hv⟩

def point (hq : 2 ≤ q) (b : Bool) (i : Fin (m+2)) : Point q m :=
  ⟨some (b,i),⟨0,size_pos hq i.val⟩⟩

theorem nontrivial (hq : 2 ≤ q) (m : ℕ) : Nontrivial (Point q m) := by
  refine ⟨point hq false 0,point hq true 0,?_⟩
  intro h
  simpa [point] using congrArg Sigma.fst h

theorem has_center (hq : 2 ≤ q) (m : ℕ) : (center q m).Nonempty :=
  card_pos.mp (by rw [center_card hq]; exact size_pos hq _)

theorem order_three (hq : 2 ≤ q) : Fintype.card (Point q 1) = q^4+4 := by
  have hh := room hq 1
  have hh' : Fintype.card (Point q 1) = ∑ c : Cell 1, width q c := by
    unfold Point
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun c _ ↦ Fintype.card_fin (width q c)
  rw [hh']
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    Fin.sum_univ_succ,width,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    sum_empty,add_zero]
  simp [sizes] at hh ⊢
  have : q^2*q^2 = q^4 := by ring
  omega

end
end CliqueTails
