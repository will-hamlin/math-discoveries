import Density

/-! The strengthened lower bound, including the necessary shape
for equality. All zero-tip branches are counted as direct leaves. -/
namespace StoneValues.Trees
open Classical Graph Node
noncomputable section
variable {n l k d : Nat} {w : Fin n → Nat} {P : SetOf (Fin n)}

def vertices (l : Nat) (w : Fin n → Nat) := size (fun _ : Node l w => True)
def direct (l : Nat) (w : Fin n → Nat) (v : Node l w) := v=hub ∨ ∃ i, v=sun i
def partOf (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n)) (v : Node l w) :=
  direct l w v ∨ groupNodes l w (fun i => w i=1) v ∨ groupNodes l w P v

theorem direct_count (l : Nat) (w : Fin n → Nat) : size (direct l w)=1+l := by
  let S : SetOf (Node l w) := fun v => ∃ i, v=sun i
  have a : size S=l :=
    named (fun i => sun i) (by intro i j e; cases e; rfl) (by intro v; simp [S,eq_comm])
  have b : size (direct l w)=size (single (hub : Node l w))+size S := by
    apply add _ (fun _ => Iff.rfl)
    rintro v (t : v=hub) ⟨j,rfl⟩
    contradiction
  rw [b,a,show size (single (hub : Node l w))=1 from unit _]

theorem reserved (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (h : ∀ i, P i → 2≤w i) :
    size (partOf l w P)=1+l+(2*times w 1+size (groupNodes l w P)) := by
  let Q := fun i => w i=1
  let S := fun x => groupNodes l w Q x ∨ groupNodes l w P x
  have a : size (partOf l w P)=size (direct l w)+size S := by
    apply add _ (fun _ => Iff.rfl)
    rintro v r (⟨i,_,e⟩|⟨i,_,e⟩) <;> rcases e with rfl|⟨j,rfl⟩ <;> simp [direct] at r
  have b : size S=size (groupNodes l w Q)+size (groupNodes l w P) := by
    apply add _ (fun _ => Iff.rfl)
    rintro v ⟨i,y,u⟩ ⟨j,z,t⟩
    have e := distinct_arms _ _ _ u t
    have := h _ z
    change w i=1 at y
    subst i
    omega
  rw [a,b,direct_count,nodes_count l w Q,per_group _ _ Q (m:=1) (fun _ t => t)]
  change _+(size Q+size Q*1+_)=_+(2*size Q+_)
  omega

theorem arm_ceiling (l : Nat) (w : Fin n → Nat) (P : SetOf (Fin n))
    (s : size P=d) (u : ∀ i, P i → 2≤w i)
    (r : ∀ i j, P i → P j → w i=w j → i=j)
    (t : 2*size (groupNodes l w P)=d*(d+5)) :
    ∀ i, P i → w i≤d+1 := by
  intro i a
  let Q := fun j => P j ∧ j≠i
  have cut : size P=size Q+1 := remove_size a
  have y := weight_bound l w Q rfl (fun _ x => u _ x.1)
    (fun i j x z => r i j x.1 z.1)
  have eq : size (groupNodes l w P)=size (groupNodes l w Q)+size (arm (l:=l) (w:=w) i) := by
    apply add
    · rintro v ⟨j,e,x⟩ z
      exact e.2 (distinct_arms j i v x z)
    · intro v
      constructor
      · rintro ⟨j,g,z⟩
        by_cases e : j=i
        · exact .inr (e ▸ z)
        · exact .inl ⟨j,⟨g,e⟩,z⟩
      · rintro (⟨j,f,z⟩|e)
        · exact ⟨j,f.1,z⟩
        · exact ⟨i,a,e⟩
  rw [eq,arm_size,←s,cut] at t
  rw [←s,cut]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at t y
  omega

theorem formula (positive : ∀ i, 0<w i) (v : (link l w).value=k) (high : 4≤k) :
    k*(k-1)+4≤2*vertices l w ∧
    (2*vertices l w=k*(k-1)+4 →
      l=2 ∧ times w 1=1 ∧
      ∃ P : SetOf (Fin n), size P=k-3 ∧ (∀ i, P i ↔ 2≤w i) ∧
        (∀ i, P i → w i≤k-2) ∧ ∀ i j, P i → P j → w i=w j → i=j) := by
  obtain ⟨directs,P,card,above,inj⟩ := requirements positive v high
  have h := reserved l w P above
  have a := weight_bound l w P card above inj
  have add : k*(k-1)+4=(k-3)*(k-3+5)+10 := by
    generalize u : k-3=d
    rw [show k=d+3 by omega,show d+3-1=d+2 by omega]
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  have s : size (partOf l w P)≤vertices l w := monotone (Q:=fun _ => True) (fun _ _ => trivial)
  rw [add]
  refine ⟨by omega,?_⟩
  intro e
  have y : 2*size (groupNodes l w P)=(k-3)*(k-3+5) := by omega
  have eq (i : Fin n) : P i ↔ 2≤w i := by
    refine ⟨above _,?_⟩
    intro m
    apply byContradiction
    intro no
    have t : ¬partOf l w P (branch i) := by
      rintro (b|⟨j,g,r⟩|⟨j,g,r⟩)
      · simp [direct] at b
      · have f := distinct_arms j i _ r (.inl rfl)
        subst j; omega
      · exact no ((distinct_arms j i _ r (.inl rfl)) ▸ g)
    have w' : size (partOf l w P)<vertices l w :=
      strict (Q:=fun _ => True) (fun _ _ => trivial) t trivial
    omega
  have upper := arm_ceiling _ _ _ card above inj y
  refine ⟨by omega,by omega,P,card,eq,?_,inj⟩
  intro i t; have := upper i t; omega

end
end StoneValues.Trees
