import Options

/-! Within a group of identical branches only the number selected matters. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {P Q : SetOf V} {gs : List (SetOf V)} {i j : V}

def trade (P : SetOf V) (i j : V) := fun x => (P x ∧ x≠i) ∨ x=j

theorem kept (a : P i) (b : ¬P j) {C : SetOf V} (h : C i ↔ C j) :
    hits C (trade P i j)=hits C P := by
  by_cases u : C i
  · let T := fun x => C x ∧ P x ∧ x≠i
    have r : meet C P=(fun x => T x ∨ x=i) := by
      funext x
      by_cases v : x=i <;> simp [v,T,meet,a,u]
    have s : meet C (trade P i j)=(fun x => T x ∨ x=j) := by
      funext x
      by_cases v : x=j <;> simp [v,T,meet,trade,h.mp u]
    unfold hits
    rw [r,s,plus _ (fun e => b e.2.1),plus _ (fun e => e.2.2 rfl)]
  · have r : meet C (trade P i j)=meet C P := by
      funext x
      by_cases l : x=i
      · simp [l,meet,u]
      by_cases v : x=j
      · simp [v,meet,mt h.mpr u]
      simp [meet,trade,l,v]
    exact congrArg size r

def missing (P Q : SetOf V) := fun x => P x ∧ ¬Q x

theorem less (a : P i) (w : ¬Q i) (e : Q j) :
    size (missing (trade P i j) Q)<size (missing P Q) := by
  apply strict _ (x:=i) _ ⟨a,w⟩
  · rintro x ⟨t,u⟩
    exact ⟨(t.resolve_right (fun d => u (d ▸ e))).1,u⟩
  · rintro ⟨(⟨_,r⟩|r),_⟩
    · contradiction
    · exact w (r ▸ e)

namespace Roots
variable {F : Roots V} {o : V}

theorem Classes.same (f : F.Classes o gs) (p : sub P (F.nbr o)) (q : sub Q (F.nbr o))
    (u : ∀ B, B ∈ gs → hits B P=hits B Q) : F.play o P=F.play o Q := by
  induction eq : size (missing P Q) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases z : n=0
    · have a : sub P Q := fun x t =>
        byContradiction (fun h => zero.mp (eq.trans z) x ⟨t,h⟩)
      have b : P=Q := by
        funext x
        refine propext ⟨a x,fun t => byContradiction (fun no => ?_)⟩
        obtain ⟨B,c,w⟩ := f.covers x (q _ t)
        obtain ⟨y,_,s,r⟩ := exchangeable w t no (u B c).symm
        exact r (a _ s)
      rw [b]
    obtain ⟨i,a,l⟩ := pos.mp (show 0<size (missing P Q) by omega)
    obtain ⟨B,t,g⟩ := f.covers _ (p i a)
    obtain ⟨j,d,r,b⟩ := exchangeable g a l (u B t)
    obtain ⟨h,s⟩ := f.swappable B t i j g d (fun e => b (e ▸ a))
    have next : sub (trade P i j) (F.nbr o) := by
      rintro x (e|e)
      · exact p x e.1
      · exact e ▸ q j r
    have v := ih _ (eq ▸ less a l r) next
      (fun C y => (kept a b (s C y)).trans (u C y)) rfl
    exact (h.change p a b).symm.trans v

theorem try_moves (F : Roots V) (o : V) {s : Nat} (u : s≤F.edges.score (single o)) :
    ∃ P, sub P (F.nbr o) ∧ F.play o P=s := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · exact ⟨fun _ => False,fun _ t => False.elim t,by
      have t : take (single o) (fun _ => False)=single o := by funext v; simp [take]
      unfold play; rw [t,e]⟩
  obtain ⟨q,m,r⟩ := (rule _ _).2 s e
  refine ⟨fresh (single o) q,?_,?_⟩
  · rintro x ⟨a,b⟩
    obtain ⟨_,y,(t : y=o),c⟩ := m.2.2 x a b
    exact t ▸ c
  · have l : take (single o) (fresh (single o) q)=q := by
      funext v
      by_cases d : single o v
      · simp [take,d,m.1 v d]
      · simp [take,fresh,d]
    unfold play; rw [l,r]

theorem Classes.bound (h : F.Classes o gs) : F.edges.score (single o)+1≤cap gs := by
  let I := Fin (F.edges.score (single o)+1)
  have a (i : I) : ∃ P, sub P (F.nbr o) ∧ F.play o P=i.val :=
    F.try_moves o (Nat.le_of_lt_succ i.isLt)
  let encode (i : I) : Fin (cap gs) := ⟨digit (choose (a i)) gs,digits _ _⟩
  have b : one encode := by
    intro i j e
    have x := choose_spec (a i)
    have y := choose_spec (a j)
    have t := h.same x.1 y.1 (counts (congrArg (@Fin.val (cap gs)) e))
    exact Fin.ext (x.2.symm.trans (t.trans y.2))
  have z : F.edges.score (single o)+1≤order (Fin (cap gs)) :=
    at_least encode b (fun _ => trivial)
  rwa [order_fin] at z

end Roots

end
end StoneValues.Linear.Wood
