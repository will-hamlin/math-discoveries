import Window
import Winner

/-! A finite rooted core with one long arm. Number the possible subgraphs
so deleting a nonempty set of core edges lowers the index. D s r describes
the moves cutting only core edges. E s c gives the possible game values c
of the remaining core when the first path edge is cut at the root. -/
namespace StarKayles
namespace Fixed

abbrev Family := Nat → Nat → Prop

def choices (D E : Family) (g : Row) (s n z : Nat) : Prop :=
  (∃ r, r<s ∧ D s r ∧ g r n=z) ∨
  (∃ c, E s c ∧ (c ^^^ value 0 (n-1))=z) ∨
  (∃ i j d, (d=1 ∨ d=2) ∧ i+j+d=n ∧ (g s i ^^^ value 0 j)=z)

def Recurrence (D E : Family) (g : Row) (k : Nat) : Prop :=
  ∀ s, s≤k → ∀ n, 0<n → Mex (choices D E g s n) (g s n)

variable {D E : Family} {g : Row} {s k n m z h : Nat}

theorem path_eq {i j : Nat} (a : 71≤i) (b : 71≤j) (r : i%12=j%12) :
    value 0 i=value 0 j := by
  have eq : index 71 i=index 71 j := by
    unfold index
    split <;> split <;> omega
  simp only [value,show start 0=71 by decide,if_neg (show i≠0 by omega),
    if_neg (show j≠0 by omega),eq]

theorem small_left (hh : 8<2^h) {x j : Nat} (hz : z<2^h)
    (e : (x ^^^ value 0 j)=z) : x<2^h := by
  have v := Nat.xor_lt_two_pow hz (Nat.lt_of_le_of_lt (path_bound j) hh)
  rw [←e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at v
  exact v

theorem split_match (hh : 8<2^h) (same : Same g k (2^h) n m)
    (hs : s≤k) (hz : z<2^h) {i j d : Nat} (hd : d=1 ∨ d=2)
    (len : i+j+d=n) (e : (g s i ^^^ value 0 j)=z) :
    ∃ u v, u+v+d=m ∧ (g s u ^^^ value 0 v)=z := by
  have a := same.large
  have b := same.large'
  have p := same.residue
  have u := small_left hh hz e
  by_cases old : i+73≤n
  · obtain ⟨t,ht,r,v⟩ := same.far hs u old rfl
    refine ⟨t,m-t-d,by omega,?_⟩
    rw [v,path_eq (by omega : 71≤m-t-d) (by omega : 71≤j) (by omega)]
    exact e
  · have t := same.near hs u (by omega : n-1-i<72)
    rw [show n-1-(n-1-i)=i by omega] at t
    exact ⟨m-1-(n-1-i),j,by omega,by rw [t.mp rfl,e]⟩

theorem choice_match (hh : 8<2^h) (same : Same g k (2^h) n m)
    (hs : s≤k) (hz : z<2^h)
    (prev : ∀ r, r<s → (g r n=z ↔ g r m=z))
    (v : choices D E g s n z) : choices D E g s m z := by
  have a := same.large
  have b := same.large'
  have p := same.residue
  rcases v with ⟨r,t,d,e⟩|⟨c,f,e⟩|⟨i,j,d,hd,len,e⟩
  · exact .inl ⟨r,t,d,(prev _ t).mp e⟩
  · refine .inr (.inl ⟨c,f,?_⟩)
    rw [path_eq (by omega : 71≤m-1) (by omega : 71≤n-1) (by omega),e]
  · obtain ⟨u,v,t,r⟩ := split_match hh same hs hz hd len e
    exact .inr (.inr ⟨u,v,d,hd,t,r⟩)

theorem mex_match {P Q : Nat → Prop} {x y B : Nat}
    (l : Mex P x) (r : Mex Q y) (u : ∀ t, t<B → (P t ↔ Q t))
    (hz : z<B) : x=z ↔ y=z := by
  constructor
  · intro e
    by_cases t : x<y
    · exact False.elim (l.1 ((u x (by omega)).mpr (r.2 x t)))
    by_cases f : y<x
    · exact False.elim (r.1 ((u y (by omega)).mp (l.2 y f)))
    omega
  · intro e
    by_cases t : x<y
    · exact False.elim (l.1 ((u x (by omega)).mpr (r.2 x t)))
    by_cases f : y<x
    · exact False.elim (r.1 ((u y (by omega)).mp (l.2 y f)))
    omega

theorem equal_now (recurs : Recurrence D E g k) (hh : 8<2^h)
    (same : Same g k (2^h) n m) : Current g k (2^h) n m := by
  have a := same.large
  have b := same.large'
  intro s hs
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro z hz
    apply mex_match (recurs s hs n (by omega)) (recurs s hs m (by omega)) _ hz
    intro t ht
    exact ⟨choice_match hh same hs ht (fun r u => ih r u (by omega) t ht),
      choice_match hh same.swap hs ht (fun r u => (ih r u (by omega) t ht).symm)⟩

/-- Every prescribed finite range of values has one common period
on all of the cores. No bound on the remaining values is assumed. -/
theorem truncated (recurs : Recurrence D E g k) (hh : 8<2^h) :
    ∃ a p, 0<p ∧ p%12=0 ∧ ∀ n, a≤n → Current g k (2^h) n (n+p) := by
  obtain ⟨u,v,lt,first⟩ := repeat_view g k (2^h)
  have r := first.residue
  have next (d : Nat) : Same g k (2^h) (u+d) (v+d) := by
    induction d with
    | zero => exact first
    | succ d ih => exact ih.step (equal_now recurs hh ih)
  refine ⟨u,v-u,by omega,by omega,?_⟩
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show u+d+(v-u)=v+d by omega]
  exact equal_now recurs hh (next d)

theorem winners (recurs : Recurrence D E g k) :
    ∃ a p, 0<p ∧ p%12=0 ∧
      ∀ n, a≤n → ∀ s, s≤k → (g s n=0 ↔ g s (n+p)=0) := by
  obtain ⟨a,p,hp,hr,rep⟩ := truncated recurs (by decide : 8<2^4)
  exact ⟨a,p,hp,hr,fun n hn s hs => rep n hn s hs 0 (by decide)⟩

/-- It suffices to bound a single row to conclude periodicity of
that row. Other rows may take values outside the bound. -/
theorem bounded (recurs : Recurrence D E g k) (hs : s≤k)
    (hh : 8<2^h) (u : ∀ n, g s n<2^h) :
    ∃ a p, 0<p ∧ p%12=0 ∧ ∀ n, a≤n → g s (n+p)=g s n := by
  obtain ⟨a,p,hp,hr,rep⟩ := truncated recurs hh
  exact ⟨a,p,hp,hr,fun n hn => (rep n hn s hs _ (u n)).mp rfl⟩

end Fixed
end StarKayles
