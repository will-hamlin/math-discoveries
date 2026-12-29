import Arrange

/-! A turn revealing d whole groups at once, even with arbitrary overlap among labels. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

def Complete (E : Graph V) (p : SetOf V) (r : Nat) :=
  Grouped E p r ∧ ∀ y, ¬core E p r y

theorem complete_next (a : Complete E p r) (m : E.Move p q) : Complete E q r := by
  refine ⟨persist a.1 m,?_⟩
  rintro y ⟨s,l,t,b⟩
  exact a.2 y ⟨s,fun z u => old m.1 (l z u),t,b⟩


theorem accessible (a : Complete E p r) : E.Near p := by
  intro y h
  apply byContradiction
  intro no
  apply a.2 y
  refine ⟨single y,by rintro z (rfl : z=y); exact h,?_,rfl⟩
  rintro x z (rfl : z=y) e
  have rd := (ready_or_hidden (E:=E) (show ¬p x from fun b => h.2 ⟨x,b,e⟩)).resolve_right
    (fun t => a.1.separate _ h _ t e)
  exact (no ⟨x,rd,e⟩).elim

theorem all_count (a : Complete E p r) : count E p r=size (E.Hidden p) := by
  have h : loose E p r=E.Hidden p := by
    funext y
    exact propext ⟨And.left,fun t => ⟨t,a.2 _⟩⟩
  rw [count,h]

theorem divisible (a : Complete E p r) : size (E.Hidden p)/r*r=size (E.Hidden p) := by
  have t := exact_count a.1
  unfold steps at t
  rwa [all_count a] at t

theorem after_batches (a : Complete E p r) {d : Nat}
    (l : d*r≤size (E.Hidden p)) :
    ∃ q, sub p q ∧ (∀ y, gains E p q y → E.Touch q y) ∧ size (E.Hidden p)=size (E.Hidden q)+d*r := by
  induction d generalizing p with
  | zero => exact ⟨p,fun _ v => v,fun _ w => (w.2 w.1).elim,by simp⟩
  | succ d ih =>
    rw [Nat.succ_mul] at l
    have v := a.1.positive
    obtain ⟨q,t⟩ := (possible a.1).mp (by rw [all_count a]; omega)
    have u := left_over t.1
    rw [t.2.1] at u
    obtain ⟨z,b,vis,y⟩ := ih (complete_next a t.1) (by omega)
    refine ⟨z,fun x e => b x (t.1.1 x e),?_,by rw [Nat.succ_mul]; omega⟩
    intro i e
    by_cases g : E.Hidden q i
    · exact vis i ⟨g,e.2⟩
    obtain ⟨x,w,c⟩ := witness t.1 (show gains E p q i from ⟨e.1,g⟩)
    exact ⟨x,b _ w.1,c⟩


theorem package_rows (a : Complete E p r) {d : Nat}
    (l : d*r≤size (E.Hidden p)) :
    ∃ s, PossibleSet E p s ∧ size s=d*r := by
  obtain ⟨q,b,vis,n⟩ := after_batches a l
  refine ⟨gains E p q,⟨fun _ h => h.1,?_⟩,?_⟩
  · intro y e
    obtain ⟨x,k,w⟩ := vis y e
    have rd := (ready_or_hidden (E:=E) (show ¬p x from fun f => e.1.2 ⟨x,f,w⟩)).resolve_right
      (fun u => a.1.separate _ e.1 _ u w)
    exact ⟨x,⟨rd,fun i u => ⟨u.1,fun g => g.2 ⟨x,k,u.2⟩⟩⟩,w⟩
  · have v : size (E.Hidden p)=size (E.Hidden q)+size (gains E p q) := by
      apply add (fun _ u t => t.2 u)
      exact fun i => ⟨fun t => or_iff_not_imp_left.mpr (fun j => ⟨t,j⟩),
        fun e => e.elim (old b) And.left⟩
    omega

theorem prescribe (a : Complete E p r) {d j : Nat} (l : d≤size (E.Hidden p)/r)
    (v : d*r≤j) (u : j≤size (E.Free p)+d*r)
    (b : 0<d*r ∨ j<size (E.Free p)) :
    ∃ q, E.Move p q ∧ size (E.Hidden q)/r=size (E.Hidden p)/r-d ∧ size (E.Free q)=j := by
  have t := a.1.positive
  obtain ⟨s,h,ns⟩ := package_rows a ((Nat.le_div_iff_mul_le t).mp l)
  obtain ⟨w,k,nw⟩ := pick (P:=E.Free p) (show j-d*r≤size (E.Free p) by omega)
  obtain ⟨q,m,e,f⟩ := reveal a.1.separate h k (by omega)
  have eq := left_over m
  rw [e,ns] at eq
  have eq' := congrArg (fun u => u/r) eq
  rw [Nat.add_mul_div_right _ _ t] at eq'
  exact ⟨_,m,by omega,by omega⟩

end
end StoneValues.HiddenGame
