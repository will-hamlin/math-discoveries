import Front

/-! Count all subsets of the available dots, including the empty choice. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {V : Type}

def picks : List V → List (List V)
  | [] => [[]]
  | x::xs =>
    let prev := picks xs
    prev ++ prev.map (x :: ·)

theorem count_picks (xs : List V) : (picks xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [picks,ih,Nat.pow_succ,Nat.mul_two]

theorem subset_picks {xs ys : List V} (h : ys ∈ picks xs) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil => simp [picks] at h; subst ys; exact List.Subset.refl _
  | cons x xs ih =>
    simp only [picks,List.mem_append,List.mem_map] at h
    rcases h with h|⟨zs,h,rfl⟩
    · exact fun _ a => List.mem_cons_of_mem _ (ih h a)
    · exact List.cons_subset_cons _ (ih h)

theorem all_picks {P : SetOf V} {xs : List V} (h : ∀ x, P x → x ∈ xs) :
    ∃ ys ∈ picks xs, ∀ i, i ∈ ys ↔ P i := by
  induction xs generalizing P with
  | nil =>
    refine ⟨[],by simp [picks],fun i => ?_⟩
    simp [show ¬P i from fun t => List.not_mem_nil (h i t)]
  | cons x xs ih =>
    obtain ⟨ys,k,a⟩ := ih (P:=fun y => P y ∧ y≠x)
      (fun y t => (List.mem_cons.mp (h y t.1)).resolve_left t.2)
    by_cases u : P x
    · refine ⟨x::ys,List.mem_append_right _ (List.mem_map.mpr ⟨_,k,rfl⟩),fun i => ?_⟩
      by_cases b : i=x <;> simp [b,u,a]
    · refine ⟨ys,List.mem_append_left _ k,fun i => ?_⟩
      by_cases b : i=x <;> simp [b,u,a]

variable [Covered V] {E : Graph V} {p : SetOf V}

theorem capacity (E : Graph V) (p : SetOf V) (label : SetOf V → Nat) {n : Nat}
    (h : ∀ j, j<n → ∃ q, (q=p ∨ E.Move p q) ∧ label q=j) :
    n≤2^size (E.Ready p) := by
  let f := fun ys : List V => label (take p (fun v => v ∈ ys))
  let xs := elems (E.Ready p)
  have sublist : List.range n ⊆ (picks xs).map f := by
    intro j hj
    obtain ⟨q,m,e⟩ := h j (List.mem_range.mp hj)
    have a : ∀ v, fresh p q v → v ∈ xs := by
      intro v t
      rcases m with rfl|s
      · exact (t.2 t.1).elim
      · exact inside.mpr (s.2.2 v t.1 t.2)
    obtain ⟨ys,u,w⟩ := all_picks a
    have l : sub p q := m.elim (fun x => x ▸ fun _ b => b) And.left
    have eq : take p (fun v => v ∈ ys)=q := by
      funext x
      refine propext ⟨fun t => t.elim (l x) (fun b => ((w x).mp b).1),fun t => ?_⟩
      exact or_iff_not_imp_left.mpr (fun b => (w x).mpr ⟨t,b⟩)
    exact List.mem_map.mpr ⟨ys,u,(congrArg label eq).trans e⟩
  have y := (List.nodup_range).length_le_of_subset sublist
  rw [List.length_range,List.length_map,count_picks] at y
  exact y

theorem options (E : Graph V) (p : SetOf V) :
    E.score p < 2^size (E.Ready p) := by
  apply capacity E p E.score (n:=E.score p+1)
  intro j h
  by_cases u : E.score p=j
  · exact ⟨_,.inl rfl,u⟩
  obtain ⟨q,g,l⟩ := (rule E p).2 j (by omega)
  exact ⟨q,.inr g,l⟩

/-- At maximum capacity, no two moves can share a value. -/
theorem injective {q r : SetOf V} (a : E.score p+1=2^size (E.Ready p))
    (m : E.Move p q) (n : E.Move p r) (e : E.score q=E.score r) : q=r := by
  apply byContradiction; intro ne
  let f := fun t => if t=q then E.score p+1 else E.score t
  have y : E.score p+2≤2^size (E.Ready p) := by
    apply capacity E p f
    intro j h
    by_cases l : E.score p+1=j
    · exact ⟨q,.inr m,by simp [f,l]⟩
    by_cases u : E.score p=j
    · exact ⟨p,.inl rfl,by simp [f,m.2.1,u]⟩
    obtain ⟨v,b,c⟩ := (rule E p).2 j (by omega)
    by_cases k : v=q
    · subst v
      exact ⟨r,.inr n,by simp [f,Ne.symm ne,←e,c]⟩
    · exact ⟨v,.inr b,by simp [f,k,c]⟩
  omega

def Bounded (E : Graph V) (d : Nat) := ∀ x, size (fun y => E y x)≤d

theorem bounded (h : Bounded E d) : E.value≤2^d := by
  apply Nat.le_of_not_gt; intro u
  obtain ⟨x,t⟩ := (opening E).2 (2^d) u
  have l : size (E.Ready (single x))≤d := by
    apply Nat.le_trans _ (h x)
    apply monotone; rintro y ⟨_,z,(rfl : z=x),a⟩; exact a
  exact Nat.not_le_of_gt (options E (single x)) (t ▸ Nat.pow_le_pow_right (by decide) l)

theorem three (h : Bounded E 3) : E.value≤8 := bounded h

end
end StoneValues.Thin
