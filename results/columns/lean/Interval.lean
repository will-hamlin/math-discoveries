import Game

/-! The nonempty columns form an interval, with consecutive nonempty
columns sharing at least one occupied row. This is weaker than connectedness.
It holds after every opening and is preserved by every legal move. -/
namespace Chain
variable {G : Graph}

/-- The scan starts in a phase equal to the alphabet size. A positive column becomes the phase.
Once a zero follows a positive column all further columns are zero. -/
def phase (G : Graph) (p x : Nat) := if p = (size G) ∧ x = 0 then (size G) else x
def left (G : Graph) (p : Nat) := if p = (size G) then 0 else p
def allowed (G : Graph) (p x : Nat) : Prop := p = (size G) ∨ x = 0 ∨ x &&& p ≠ 0
instance (G : Graph) (p x : Nat) : Decidable (allowed G p x) := by unfold allowed; infer_instance

def Along (G : Graph) : Nat → List Nat → Prop
  | p, [] => p ≠ (size G)
  | p, x::xs => x < (size G) ∧ allowed G p x ∧ Along G (phase G p x) xs

theorem zero_tail {xs : List Nat} (h : Along G 0 xs) : xs.headD 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [allowed,Ne.symm (size_ne G)] using h.2.1

private def Related (G : Graph) (p q x : Nat) : Prop :=
  if p = (size G) then q = (size G) ∨ (q ≠ (size G) ∧ q ≠ 0 ∧ sub q x)
  else q ≠ (size G) ∧ (p = 0 ∨ sub p q)

private theorem overlap {p q x y : Nat} (a : x &&& p ≠ 0)
    (h : sub p q) (g : sub x y) : y &&& q ≠ 0 := by
  obtain ⟨j,hj⟩ := witness a
  obtain ⟨u,v⟩ := (hand _ _ _).mp hj
  exact ne_of_has ((hand _ _ _).mpr ⟨subset.mp g j u,subset.mp h j v⟩)

private theorem preserved {p q : Nat} {xs ys : List Nat} (a : Along G p xs)
    (b : Grow G (left G p) xs ys) (c : Related G p q (xs.headD 0)) : Along G q ys := by
  induction xs generalizing p q ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [Along] at a ⊢
      exact (show q ≠ (size G) ∧ _ from (by simpa [Related,a] using c)).1
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx,ok,tail⟩ := a
      obtain ⟨hy,subxy,need_y,rest⟩ := b
      have head : Related G p q x := c
      have nz : y ≠ (size G) := by omega
      have ext' : sub y (cover G (left G p) x ||| xs.headD 0) := need_iff.mp need_y
      refine ⟨hy,?_⟩
      have a' : allowed G q y ∧ Related G (phase G p x) (phase G q y) (xs.headD 0) := by
        by_cases hx0 : x = 0
        · subst x
          by_cases hp : p = (size G)
          · subst p
            simp only [Related,if_true] at head
            have hq : q = (size G) := head.resolve_right fun ⟨_,n,h⟩ => n (sub_zero h)
            subst q
            have he : sub y (xs.headD 0) := by simpa [cover,left] using ext'
            by_cases h : y = 0
            · simp [h,allowed,Related,phase]
            · simp [h,nz,allowed,Related,phase]; simpa using he
          · simp only [Related,hp,if_false] at head
            have e := zero_tail (show Along G 0 xs from (by simpa [phase,hp] using tail))
            rw [e] at ext'
            have h : sub y p := by simpa [cover,left,hp] using ext'
            have hq := head.1
            refine ⟨?_,by simp [Related,phase,hp,hq,nz,Ne.symm (size_ne G)]⟩
            by_cases z : y = 0
            · exact Or.inr (Or.inl z)
            have h' := h.trans (head.2.resolve_left (fun g => z (sub_zero (g ▸ h))))
            exact Or.inr (Or.inr (by rw [show y &&& q = y from h']; exact z))
        · have ny : y ≠ 0 := fun e => hx0 (sub_zero (e ▸ subxy))
          refine ⟨?_,by simp [Related,phase,hx0,ny,nz,subxy,show x ≠ (size G) by omega]⟩
          by_cases hp : p = (size G)
          · simp only [Related,hp,if_true] at head
            rcases head with h|⟨_,n,h⟩
            · exact Or.inl h
            have eq : q &&& y = q := h.trans subxy
            exact Or.inr (Or.inr (by rw [Nat.and_comm,eq]; exact n))
          · simp only [Related,hp,if_false] at head
            have g := (ok.resolve_left hp).resolve_left hx0
            have h := head.2.resolve_left (fun e => g (by simp [e]))
            exact Or.inr (Or.inr (overlap g h subxy))
      have l : left G (phase G p x) = x := by
        by_cases e : x = 0
        · subst x; by_cases hp : p = (size G) <;> simp [left,phase,hp]
        · simp [left,phase,e,show x ≠ (size G) by omega]
      rw [← l] at rest
      exact ⟨a'.1,ih tail rest a'.2⟩

theorem Along.grow {xs ys : List Nat} (a : Along G (size G) xs) (b : Grow G 0 xs ys) :
    Along G (size G) ys := preserved a (by simpa [left] using b) (by simp [Related])

def Kernel (G : Graph) (P : List Nat → Prop) : Prop :=
  ∀ xs, Along G (size G) xs → (P xs ↔ ¬ ∃ ys, Grow G 0 xs ys ∧ xs ≠ ys ∧ P ys)

theorem Kernel.correct {P : List Nat → Prop} (k : Kernel G P) {xs : List Nat}
    (a : Along G (size G) xs) : Losing G xs ↔ P xs := by
  induction he : vacancies G xs using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    have step {ys : List Nat} (g : Grow G 0 xs ys) (h : xs ≠ ys) :
        Losing G ys ↔ P ys := by
      have lt := (smaller g).2 h
      rw [he] at lt
      exact ih _ lt (a.grow g) rfl
    rw [k xs a,Losing]
    constructor
    · rintro h ⟨ys,g,d,p⟩
      exact h _ ⟨g,d⟩ ((step g d).mpr p)
    · intro h ys hm hp
      exact h ⟨ys,hm.1,hm.2,(step hm.1 hm.2).mp hp⟩

end Chain
