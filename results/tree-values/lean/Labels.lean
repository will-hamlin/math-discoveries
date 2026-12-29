import Arms

/-! Exact values of the pendant openings, and a programmable set of
small values at the branch vertices. -/
namespace StoneValues.Trees
open Graph Node Classical
noncomputable section
variable {n l : Nat} {w : Fin n → Nat}

theorem only_at {x y : Node l w} (e : x≠y) (r : ∀ z, link l w x z ↔ z=y) :
    (link l w).score (single x)=
      if (link l w).score (take (single x) (single y))=0 then 1 else 0 := by
  apply one_choice
  · exact ⟨Ne.symm e,x,rfl,((simple l w).2 _ _).mp ((r y).mpr rfl)⟩
  · rintro z ⟨_,u,(h : u=x),a⟩
    subst u
    exact (r z).mp (((simple l w).2 _ _).mp a)

theorem opening_direct (w : Fin n → Nat) (i : Fin l) (hl : 2≤l) :
    (link l w).score (single (sun i))=0 := by
  rw [only_at (y:=hub) (by simp) (fun z => sun_link z i)]
  have a : ∃ j : Fin l, j≠i := by
    by_cases q : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro h; have u := congrArg Fin.val h; simp only at u; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro h; have u := congrArg Fin.val h; simp only at u; omega⟩
  obtain ⟨j,b⟩ := a
  have t : (link l w).Free (take (single (sun i)) (single hub)) (sun j) :=
    sun_free (.inr rfl) j (by simp [single,take,b])
  have z := Nat.lt_of_lt_of_le (pos.mpr ⟨sun j,t⟩) (free_bound _ _)
  rw [if_neg (Nat.ne_of_gt z)]

theorem opening_tip (l : Nat) (w : Fin n → Nat) (i : Fin n) (j : Fin (w i))
    (hl : 2≤l) :
    (link l w).score (single (tip i j))=if w i=1 then 1 else 0 := by
  rw [only_at (y:=branch i) (by simp) (fun z => tip_link z i j)]
  let p : SetOf (Node l w) := take (single (tip i j)) (single (branch i))
  have b : p (branch i) := .inr rfl
  by_cases one : w i=1
  · have s : ∀ v, p v → v=branch i ∨ ∃ j, v=tip i j := by
      rintro v (u|u)
      · exact .inr ⟨j,u⟩
      · exact .inl u
    have h := fork i p (by omega) b s
    have e : size (tips i p)=0 := by
      apply zero.mpr
      rintro v ⟨no,k,rfl⟩
      have t : k=j := by omega
      exact no (.inl (by rw [t]; rfl))
    rw [if_pos (h.trans e),if_pos one]
  · have a : ∃ k : Fin (w i), k≠j := by
      by_cases q : j.val=0
      · exact ⟨⟨1,by omega⟩,by intro h; have u := congrArg Fin.val h; simp only at u; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro h; have u := congrArg Fin.val h; simp only at u; omega⟩
    obtain ⟨k,d⟩ := a
    have f := tip_free b k (by simp [p,single,take,d])
    have z := Nat.lt_of_lt_of_le (pos.mpr ⟨_,f⟩) (free_bound _ _)
    rw [if_neg (Nat.ne_of_gt z),if_neg one]

theorem menu (l : Nat) (w : Fin n → Nat) (hl : 2≤l)
    (small : ∀ i, w i<l) (z : Nat) (hz : z<l) :
    (link l w).Starts z ↔ z=0 ∨ ∃ i, w i=z := by
  constructor
  · rintro ⟨v,f⟩
    cases v with
    | hub => have := center l w; omega
    | sun i => exact .inl (f.symm.trans (opening_direct w i hl))
    | branch i => exact .inr ⟨i,(opening_branch l w i (small i)).symm.trans f⟩
    | tip i j =>
      rw [opening_tip l w i j hl] at f
      by_cases a : w i=1
      · exact .inr ⟨i,by rw [if_pos a] at f; omega⟩
      · left; rw [if_neg a] at f; omega
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨sun ⟨0,by omega⟩,opening_direct w _ hl⟩
    · exact ⟨branch i,opening_branch l w i (small i)⟩

theorem prescribed (l : Nat) (w : Fin n → Nat) (hl : 2≤l)
    (small : ∀ i, w i<l) (k : Nat) (low : k<l) (pos : 0<k)
    (skipValue : ∀ i, w i≠k)
    (coverAll : ∀ x, 0<x → x<k → ∃ i, w i=x) :
    (link l w).value=k := by
  apply (opening _).unique
  constructor
  · intro t
    rcases (menu _ _ hl small _ low).mp t with e|⟨i,e⟩
    · omega
    · exact skipValue i e
  · intro x hx
    apply (menu _ _ hl small _ (by omega)).mpr
    by_cases u : x=0
    · exact .inl u
    · exact .inr (coverAll x (by omega) hx)

end
end StoneValues.Trees
