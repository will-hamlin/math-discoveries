import Selector

/-! A reserve opening cannot supply the forbidden score. -/
namespace StoneValues.Linear.Data
open Classical Graph
noncomputable section
variable {t b d m k : Nat} {M : Data t b d}
variable {p q : SetOf (Board t b d)} {i j : Fin t}


theorem full_pool (g : M.Good m k) (a : q (pickA i)) {y : Fin d} (l : q (bank y))
    (u : ∀ x, ¬q (pool x)) : M.E.score q=left q ∧ b≤left q := by
  have many : size (fun x => ¬M.H i x)≤size (M.E.Free q) := by
    rw [←sizeB t d]
    apply monotone
    rintro _ ⟨x,h,rfl⟩
    exact b_free a h (u x)
  constructor
  · apply full _ _ (near g a)
    have := g.enough
    have := g.count i
    have := complement (M.H i)
    have := both (M:=M) a l
    omega
  · exact at_least pool (by intro i j e; simpa [pool] using e) u

theorem pool_untouched {P : SetOf (Fin d)}
    (s : M.E.Move (Ds P) q) (x : Fin b) : ¬q (pool x) := by
  apply untouched s
  refine ⟨by simp [push,Ds,pool,bank],?_⟩
  rintro ⟨_,⟨y,_,rfl⟩,e⟩
  exact e

theorem bank_high (g : M.Good m k) (e : k<b) (y : Fin d) :
    M.E.score (single (bank y))≠k := by
  have a : Embed (clique (Fin d)) M.E bank :=
    ⟨by intro i j v; simpa [bank] using v,fun _ _ => Iff.rfl⟩
  have h : Expensive M.E bank k := by
    intro P nonempty q s no
    obtain ⟨z,v⟩ := nonempty
    have act : ∃ i, q (pickA i) := by
      apply byContradiction; intro absent
      apply no
      rintro (j|(x|y)) t
      · exact False.elim (absent ⟨j,t⟩)
      · exact False.elim (pool_untouched s x t)
      · exact ⟨y,rfl⟩
    obtain ⟨i,u⟩ := act
    have l : q (bank z) := s.1 _ ⟨z,v,rfl⟩
    have w := full_pool g u l (pool_untouched s)
    omega
  intro value
  have v := (a.open_at h y (Nat.le_refl k)).mp value
  have l := complete y
  rw [v,order_fin] at l
  have := g.large
  omega

theorem bank_hit (g : M.Good m k) (e : b+t≤k) (y : Fin d) (up : k+2≤t+b+d) :
    M.E.Reach (single (bank y)) k := by
  obtain ⟨i,r⟩ := g.bank_live y
  let P := fun x : Fin d => x≠y
  have h : size P+1=d := by
    have s := complement (single y)
    rw [show size (single y)=1 from unit _] at s
    exact (Nat.add_comm _ _).trans s
  obtain ⟨U,subU,n⟩ := pick (P:=P) (show t+b+d-(k+2)≤size P by omega)
  let B := fun v : Board t b d => v=pickA i ∨ Ds U v
  have w : size B=1+size U := by
    rw [←unit (pickA (b:=b) (d:=d) i),←sizeD t b U]
    apply add _ (fun _ => Iff.rfl)
    rintro _ rfl ⟨_,_,l⟩; cases l
  have available : sub B (M.E.Ready (single (bank y))) := by
    rintro _ (rfl|⟨j,f,rfl⟩)
    · exact ⟨by simp [single,bank,pickA],_,rfl,r⟩
    · have v : j≠y := subU j f
      exact ⟨by simp [single,bank,v],_,rfl,v⟩
  obtain ⟨s,z⟩ := play_size available (by omega)
  let q := take (single (bank y)) B
  have a : q (pickA i) := .inr (.inl rfl)
  have l : q (bank y) := .inl rfl
  have u : ∀ x, ¬q (pool x) := by simp [q,take,B,single,pickA,pool,bank,Ds,push]
  refine ⟨q,s,?_⟩
  rw [(full_pool g a l u).1]
  have o := left_one (bank (t:=t) (b:=b) y)
  rw [volume] at o
  change _=left q+_ at z
  omega

theorem bank_miss (g : M.Good m k) (y : Fin d) :
    M.E.score (single (bank y))≠k := by
  rcases g.allowed with e|e
  · exact bank_high g e y
  intro u
  have z := bound M.E (single (bank y))
  have o := left_one (bank (t:=t) (b:=b) y)
  rw [volume] at o
  have := g.pad
  have a := bank_hit g e y (by omega)
  exact (rule M.E (single (bank y))).1 (u.symm ▸ a)

theorem offer (g : M.Good m k) : Offers m (m+t) k (3*(t+b+d)) := by
  refine ⟨Board t b d,inferInstance,M.E,simple M,?_,?_,?_⟩
  · rw [volume]; exact Nat.le_refl _
  · rintro ⟨(i|(x|y)),v⟩
    · have s := selector g i
      change M.E.score (single (pickA i))=k at v
      have := g.ok; omega
    · have s := pool_zero g x
      change M.E.score (single (pool x))=k at v
      have := g.ok; have := g.many; omega
    · exact bank_miss g y v
  · intro z lo hi
    let i : Fin t := ⟨z-m,by omega⟩
    exact ⟨pickA i,(selector g i).trans (by simp only [i]; omega)⟩

end
end StoneValues.Linear.Data
