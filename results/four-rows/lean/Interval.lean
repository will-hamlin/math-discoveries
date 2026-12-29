import Growth

/-! The nonempty columns form an interval, with consecutive nonempty
columns sharing at least one occupied row. This is weaker than connectedness.
It holds after every opening and is preserved by every legal move. -/
namespace Strip.Scan

/-- The scan starts in phase 16. A positive column becomes the phase.
Once a zero follows a positive column all further columns are zero. -/
def phase (p x : Nat) := if p = 16 ∧ x = 0 then 16 else x
def left (p : Nat) := if p = 16 then 0 else p
def allowed (p x : Nat) : Prop := p = 16 ∨ x = 0 ∨ x &&& p ≠ 0
instance (p x : Nat) : Decidable (allowed p x) := by unfold allowed; infer_instance

def Along : Nat → List Nat → Prop
  | p, [] => p ≠ 16
  | p, x::xs => x < 16 ∧ allowed p x ∧ Along (phase p x) xs

theorem Along.fits {p : Nat} {xs : List Nat} (h : Along p xs) : Fits xs := by
  induction xs generalizing p with
  | nil => simp [Fits]
  | cons _ _ ih => exact fits_cons.mpr ⟨h.1,ih h.2.2⟩

theorem zero_tail {xs : List Nat} (h : Along 0 xs) : xs.headD 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [allowed] using h.2.1

private def Related (p q x : Nat) : Prop :=
  if p = 16 then q = 16 ∨ (q ≠ 16 ∧ q ≠ 0 ∧ sub q x)
  else q ≠ 16 ∧ (p = 0 ∨ sub p q)

private theorem overlap {p q x y : Nat} (a : x &&& p ≠ 0)
    (h : sub p q) (g : sub x y) : y &&& q ≠ 0 := by
  obtain ⟨j,hj⟩ := witness a
  obtain ⟨u,v⟩ := (hand _ _ _).mp hj
  exact ne_of_has ((hand _ _ _).mpr ⟨subset.mp g j u,subset.mp h j v⟩)

private theorem preserved {p q : Nat} {xs ys : List Nat} (a : Along p xs)
    (b : Grow (left p) xs ys) (c : Related p q (xs.headD 0)) : Along q ys := by
  induction xs generalizing p q ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [Along] at a ⊢
      exact (show q ≠ 16 ∧ _ from (by simpa [Related,a] using c)).1
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx,ok,tail⟩ := a
      obtain ⟨hy,subxy,need_y,rest⟩ := b
      have head : Related p q x := c
      have nz : y ≠ 16 := by omega
      have ext' : sub y (cover (left p) x ||| xs.headD 0) := need_iff.mp need_y
      refine ⟨hy,?_⟩
      have a' : allowed q y ∧ Related (phase p x) (phase q y) (xs.headD 0) := by
        by_cases hx0 : x = 0
        · subst x
          by_cases hp : p = 16
          · subst p
            simp only [Related,if_true] at head
            have hq : q = 16 := head.resolve_right fun ⟨_,n,h⟩ => n (sub_zero h)
            subst q
            have he : sub y (xs.headD 0) := by simpa [cover,left] using ext'
            by_cases h : y = 0
            · simp [h,allowed,Related,phase]
            · simp [h,nz,allowed,Related,phase]; simpa using he
          · simp only [Related,hp,if_false] at head
            have e := zero_tail (show Along 0 xs from (by simpa [phase,hp] using tail))
            rw [e] at ext'
            have h : sub y p := by simpa [cover,left,hp] using ext'
            have hq := head.1
            refine ⟨?_,by simp [Related,phase,hp,hq,nz]⟩
            by_cases z : y = 0
            · exact Or.inr (Or.inl z)
            have h' := h.trans (head.2.resolve_left (fun g => z (sub_zero (g ▸ h))))
            exact Or.inr (Or.inr (by rw [show y &&& q = y from h']; exact z))
        · have ny : y ≠ 0 := fun e => hx0 (sub_zero (e ▸ subxy))
          refine ⟨?_,by simp [Related,phase,hx0,ny,nz,subxy,show x ≠ 16 by omega]⟩
          by_cases hp : p = 16
          · simp only [Related,hp,if_true] at head
            rcases head with h|⟨_,n,h⟩
            · exact Or.inl h
            have eq : q &&& y = q := h.trans subxy
            exact Or.inr (Or.inr (by rw [Nat.and_comm,eq]; exact n))
          · simp only [Related,hp,if_false] at head
            have g := (ok.resolve_left hp).resolve_left hx0
            have h := head.2.resolve_left (fun e => g (by simp [e]))
            exact Or.inr (Or.inr (overlap g h subxy))
      have l : left (phase p x) = x := by
        by_cases e : x = 0
        · subst x; by_cases hp : p = 16 <;> simp [left,phase,hp]
        · simp [left,phase,e,show x ≠ 16 by omega]
      rw [← l] at rest
      exact ⟨a'.1,ih tail rest a'.2⟩

theorem Along.grow {xs ys : List Nat} (a : Along 16 xs) (b : Grow 0 xs ys) :
    Along 16 ys := preserved a b (by simp [Related])

end Strip.Scan
