import Pascal

/-! Uniqueness with fixed choices on the smaller piles. Permuting
zeros and ones has no effect on the rest of the game. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

theorem same_bottom (s : Towers k x) (p : Pick x y) (q : Pick x z)
    (e : g y=g z) (h : y.drop k=z.drop k) : y=z := by
  induction k generalizing x y z with
  | zero => simpa using h
  | succ k ih =>
    cases x with
    | nil => cases s
    | cons n x =>
      rw [Towers] at s
      obtain ⟨i,a,rfl,l,d⟩ := pick_cases p
      obtain ⟨j,b,rfl,r,u⟩ := pick_cases q
      have f := head_bit s.1 l d
      have w := head_bit s.1 r u
      have t := ih s.2 l r (by omega) h
      subst b
      have m : i=j := by
        rcases d with a₁|a₁ <;> rcases u with p|p
        · omega
        · rw [show i=j+1 by omega] at e; exact False.elim (straight a j e.symm)
        · rw [show j=i+1 by omega] at e; exact False.elim (straight a i e)
        · omega
      rw [m]

theorem pick_drop (p : Pick x y) (k : Nat) : Pick (x.drop k) (y.drop k) := by
  induction k generalizing x y with
  | zero => simpa
  | succ k ih =>
    cases x with
    | nil =>
      rcases p with rfl|t
      · exact .inl rfl
      · cases t
    | cons n x =>
      obtain ⟨m,z,rfl,t,_⟩ := pick_cases p
      exact ih t

inductive Same : List Nat → List Nat → Prop
  | bits {x y : List Nat} : odds x=x.sum → odds y=y.sum → x.sum=y.sum → Same x y
  | keep {x y : List Nat} {n : Nat} : Same x y → Same (n::x) (n::y)

theorem flip (a : Same x y) : Same y x := by
  induction a with
  | bits l r e => exact .bits r l e.symm
  | keep _ ih => exact .keep ih

theorem mirror (a : Same x y) (p : Step x z) : ∃ w, Step y w ∧ Same z w := by
  induction a generalizing z with
  | bits l r e =>
    have d := down p
    rename_i u v
    have f := counts v
    obtain ⟨w,t,i,_⟩ := select_step v (v.sum-z.sum) 0 (by omega) (by omega) (by omega)
    exact ⟨w,t,.bits (bits_pick l (.inr p)) (bits_pick r (.inr t)) (by omega)⟩
  | keep a ih =>
    cases p with
    | head => exact ⟨_,.head,.keep a⟩
    | tail t =>
      obtain ⟨w,u,e⟩ := ih t
      exact ⟨_,.tail u,.keep e⟩
    | both t =>
      obtain ⟨w,u,e⟩ := ih t
      exact ⟨_,.both u,.keep e⟩

theorem same_value (a : Same x y) : g x=g y := by
  induction e : x.sum+y.sum using Nat.strongRecOn generalizing x y with
  | ind h ih =>
    by_cases p : g x<g y
    · obtain ⟨v,t,r⟩ := opt p
      obtain ⟨w,q,u⟩ := mirror (flip a) t
      have d := down t
      have f := down q
      have i := ih _ (by show v.sum+w.sum<h; omega) u rfl
      have j := diff q
      omega
    by_cases q : g y<g x
    · obtain ⟨v,t,r⟩ := opt q
      obtain ⟨w,l,u⟩ := mirror a t
      have d := down t
      have f := down l
      have i := ih _ (by show v.sum+w.sum<h; omega) u rfl
      have j := diff l
      omega
    omega

end
end PileCodes
