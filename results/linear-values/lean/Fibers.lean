import Sets

/-! Count fibers and encode a pair of finite indices as one index. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V W : Type} [Covered V] [Covered W]

theorem map_bound {P : SetOf V} {Q : SetOf W} (f : V → W)
    (inside : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x=f y → x=y) : size P≤size Q := by
  have t : ((elems P).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (clean P).imp_of_mem
    intro x y l r u e
    exact u (inj x y (StoneValues.inside.mp l) (StoneValues.inside.mp r) e)
  have h := t.length_le_of_subset (l₂:=elems Q) (by
    intro y r
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp r
    exact StoneValues.inside.mpr (inside x (StoneValues.inside.mp b)))
  rwa [List.length_map] at h

theorem fields {P : SetOf V} {Q : SetOf W} {k : Nat} (f : V → W) (g : V → Fin k)
    (h : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x=f y → g x=g y → x=y) : size P≤k*size Q := by
  induction eq : size Q using Nat.strongRecOn generalizing P Q with
  | ind n ih =>
    by_cases e : n=0
    · have y : size P=0 := zero.mpr (fun x a => (zero.mp (eq.trans e)) (f x) (h x a))
      omega
    obtain ⟨y,hy⟩ := pos.mp (show 0<size Q by omega)
    let U := fun x => P x ∧ f x=y
    let T := fun x => P x ∧ ¬U x
    let R := fun z => Q z ∧ z≠y
    have a : size P=size U+size T := split (fun _ r => r.1)
    have b : size Q=1+size R := by
      have u := split (P:=single y) (Q:=Q) (by rintro _ (e : _=y); exact e ▸ hy)
      rw [show size (single y)=1 from unit _] at u
      exact u
    have c : size U≤k := by
      rw [←order_fin k]
      exact map_bound g (Q:=fun _ => True) (fun _ _ => trivial)
        (fun x z p q w => inj x z p.1 q.1 (p.2.trans q.2.symm) w)
    have d := ih (size R) (by omega) (P:=T) (Q:=R)
      (fun x t => ⟨h x t.1,fun e => t.2 ⟨t.1,e⟩⟩)
      (fun x y u v => inj x y u.1 v.1) rfl
    rw [←eq,b,Nat.mul_add,Nat.mul_one]
    omega

variable {q t : Nat}

theorem nonzero_slot (x : Fin (q*t)) : 0<t := by
  by_cases e : t=0
  · subst t; simp at x; exact Fin.elim0 x
  · omega

def row (x : Fin (q*t)) : Fin t :=
  ⟨x.val%t,Nat.mod_lt _ (nonzero_slot x)⟩
def block (x : Fin (q*t)) : Fin q :=
  ⟨x.val/t,(Nat.div_lt_iff_lt_mul (nonzero_slot x)).mpr x.isLt⟩

theorem grid (x y : Fin (q*t)) (e : row x=row y) (f : block x=block y) : x=y := by
  have l := congrArg Fin.val e
  have r := congrArg Fin.val f
  simp only [row,block] at l r
  apply Fin.ext
  exact (Nat.mod_add_div x.val t).symm.trans (by rw [l,r,Nat.mod_add_div])

def cell (i : Fin q) (x : Fin t) : Fin (q*t) := by
  refine ⟨x.val+t*i.val,?_⟩
  have h := Nat.mul_le_mul_left t i.isLt
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm q t]
  omega

theorem cell_row (i : Fin q) (x : Fin t) : row (cell i x)=x := by
  apply Fin.ext
  simp only [row,cell,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt]

theorem cell_block (i : Fin q) (x : Fin t) : block (cell i x)=i := by
  apply Fin.ext
  have g : 0<t := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  simp [block,cell,Nat.add_mul_div_left _ _ g,Nat.div_eq_of_lt x.isLt]

end
end StoneValues.Linear
