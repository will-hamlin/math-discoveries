import Attach

/-! The chain game and literal graph moves agree in both directions. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {V : Type} {k : Nat} {E : Graph V} {u : V}
variable {p q : SetOf V} {a b : Nat}

variable [Covered V]

theorem extend_out (h : p u) (l : a≤k) {s : SetOf (Sum V (Fin k))}
    (m : (appendArm E u k).Move (marked p k a) s) :
    ∃ q b, (arena E).extend.move (p,a) (q,b) ∧ s=marked q k b := by
  let q := fun x => s (.inl x)
  have inc : sub p q := fun x t => m.1 (.inl x) t
  have prev : p=q ∨ E.Move p q := by
    by_cases same : p=q
    · exact .inl same
    · exact .inr ⟨inc,same,fun x w y =>
        (inside_ready (a:=a) (k:=k) h x).mp (m.2.2 (.inl x) w y)⟩
  have rest (j : Fin k) (v : s (.inr j)) : a≤j.val ∨ j.val+1=a := by
    by_cases e : a≤j.val
    · exact .inl e
    · exact .inr ((tip_ready h l j).mp (m.2.2 _ v e))
  by_cases w : ∃ j : Fin k, s (.inr j) ∧ j.val<a
  · obtain ⟨i,u',v⟩ := w
    have y : i.val+1=a := (rest i u').resolve_left (by omega)
    refine ⟨q,i.val,?_,?_⟩
    · rcases prev with e|t
      · exact .inr ⟨e,y.symm⟩
      · exact .inl ⟨t,.inr y.symm⟩
    · funext x
      cases x with
      | inl => rfl
      | inr j =>
        apply propext
        change s (.inr j) ↔ i.val≤j.val
        constructor
        · intro t; have := rest j t; omega
        · intro t
          by_cases z : i=j
          · subst j; exact u'
          · exact m.1 (.inr j) (show a≤j.val by omega)
  · have eq : s=marked q k a := by
      funext x; cases x with
      | inl => rfl
      | inr j =>
        apply propext
        change s (.inr j) ↔ a≤j.val
        exact ⟨fun b => Nat.le_of_not_gt (fun c => w ⟨_,b,c⟩),m.1 (.inr j)⟩
    have r : p≠q := fun e => m.2.1 ((congrArg (fun x => marked x k a) e).trans eq.symm)
    exact ⟨q,a,.inl ⟨prev.resolve_left r,.inl rfl⟩,eq⟩

theorem extend_in (h : p u) (l : a≤k) (t : (arena E).extend.move (p,a) (q,b)) :
    (appendArm E u k).Move (marked p k a) (marked q k b) := by
  have s : (p=q ∨ E.Move p q) ∧ b≤a ∧ a≤b+1 ∧ (p=q → b<a) := by
    change (E.Move p q ∧ (a=b ∨ a=b+1)) ∨ (p=q ∧ a=b+1) at t
    rcases t with ⟨m,v⟩|⟨m,v⟩
    · exact ⟨.inr m,by omega,by omega,fun e => (m.2.1 e).elim⟩
    · exact ⟨.inl m,by omega,by omega,fun _ => by omega⟩
  refine ⟨?_,?_,?_⟩
  · rintro (x|i) y
    · exact s.1.elim (fun e => e ▸ show p x from y) (fun e => e.1 x y)
    · exact Nat.le_trans s.2.1 y
  · intro e
    have v : p=q := funext (fun x => congrFun e (.inl x))
    have w := s.2.2.2 v
    let j : Fin k := ⟨b,by omega⟩
    have c : marked q k b (.inr j) := Nat.le_refl b
    have d : a≤b := show marked p k a (.inr j) from e.symm ▸ c
    omega
  · rintro (x|i) y z
    · apply (inside_ready h x).mpr
      rcases s.1 with rfl|m
      · contradiction
      · exact m.2.2 _ y z
    · apply (tip_ready h l i).mpr
      change b≤i.val at y
      change ¬a≤i.val at z
      omega

theorem attached (h : p u) (l : a≤k) :
    (appendArm E u k).score (marked p k a)=(arena E).row p a := by
  induction eq : left p+a using Nat.strongRecOn generalizing p a with
  | ind n ih =>
    have child (q b) (t : (arena E).extend.move (p,a) (q,b)) :
        (appendArm E u k).score (marked q k b)=(arena E).row q b := by
      have u' : q u ∧ b≤a := by
        change (E.Move p q ∧ (a=b ∨ a=b+1)) ∨ (p=q ∧ a=b+1) at t
        rcases t with ⟨m,e⟩|⟨rfl,e⟩
        · exact ⟨m.1 _ h,by omega⟩
        · exact ⟨h,by omega⟩
      have d : left q+b<left p+a := (arena E).extend.down t
      exact ih _ (by omega : left q+b<n) u'.1 (Nat.le_trans u'.2 l) rfl
    apply (rule _ _).unique
    constructor
    · rintro ⟨s,m,w⟩
      obtain ⟨q,b,t,rfl⟩ := extend_out h l m
      exact (arena E).extend.different t ((child q b t).symm.trans w)
    · intro z v
      obtain ⟨⟨q,b⟩,t,r⟩ := ((arena E).extend.rating (p,a)).1.2 z v
      exact ⟨_,extend_in h l t,(child q b t).trans r⟩

end
end StoneValues.Thin
