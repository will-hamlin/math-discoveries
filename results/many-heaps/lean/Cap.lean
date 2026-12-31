import Many

/-! A bound independent of the size of the last pile. Adapted from
the common-value proof of Question 3 in aliromman's SelectiveCompound
notes. The lower ends of the sequences here can be far below c. -/
namespace Many

variable {α : Type} {R : Arena α} {x y : α} {a b i j c d : Nat}

/-- Fit two disjoint increasing lists into the same interval. -/
theorem pack (f g : Nat → Nat) {r s w z : Nat}
    (fr : ∀ {u v}, u < v → f u < f v) (gr : ∀ {u v}, u < v → g u < g v)
    (lf : ∀ u, u < r → w ≤ f u ∧ f u < z)
    (lg : ∀ u, u < s → w ≤ g u ∧ g u < z)
    (sep : ∀ u, u < r → ∀ v, v < s → f u ≠ g v) :
    r+s ≤ z-w := by
  let h := fun i => if i < r then f i else g (i-r)
  have ord {u v} (e : u < v) (l : v < r+s) : h u ≠ h v := by
    unfold h
    split <;> split
    · exact Nat.ne_of_lt (fr e)
    · exact sep u (by omega) (v-r) (by omega)
    · omega
    · exact Nat.ne_of_lt (gr (by omega))
  have nd : ((List.range (r+s)).map h).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro u v hu hv he p
    have uu := List.mem_range.mp hu
    have vv := List.mem_range.mp hv
    have na : ¬ u < v := fun q => ord q vv p
    have nb : ¬ v < u := fun q => ord q uu p.symm
    exact he (by omega)
  have sub : (List.range (r+s)).map h ⊆ List.range' w (z-w) := by
    intro v hv
    obtain ⟨u,l,rfl⟩ := List.mem_map.mp hv
    have := List.mem_range.mp l
    have fit : w ≤ h u ∧ h u < z := by
      unfold h
      split
      · exact lf u (by omega)
      · exact lg (u-r) (by omega)
    exact List.mem_range'.mpr ⟨h u - w,by omega,by omega⟩
  simpa using nd.length_le_of_subset sub

theorem last_true (P : Nat → Prop) (h : ∃ i, i ≤ a ∧ P i) :
    ∃ i, i ≤ a ∧ P i ∧ ∀ j, i < j → j ≤ a → ¬ P j := by
  induction a with
  | zero =>
    obtain ⟨i,l,q⟩ := h
    exact ⟨i,l,q,fun j e f => by omega⟩
  | succ a ih =>
    by_cases b : P (a+1)
    · exact ⟨a+1,by omega,b,fun j e f => by omega⟩
    obtain ⟨i,l,q⟩ := h
    have lt : i ≠ a+1 := fun e => b (e ▸ q)
    obtain ⟨k,hk,pk,m⟩ := ih ⟨i,by omega,q⟩
    refine ⟨k,by omega,pk,?_⟩
    intro j ge le
    by_cases z : j=a+1
    · exact z.symm ▸ b
    exact m j ge (by omega)

/-- If a deficit remains after the reserve, its size constrains the
choice of factors. We use the last value shared with a deepest option. -/
theorem deficit (depth : R.depth x = d) (start : d ≤ a)
    (low : F R a x c < a+d+c) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ a+c+m ≤ F R a x c+1 ∧ a ≤ (m+1)*(d-m) := by
  induction d generalizing a x with
  | zero =>
    have := reserve R (x:=x) (a:=a) (by omega) c
    omega
  | succ d ih =>
    obtain ⟨y,move,de⟩ := R.longest x (by omega)
    have dy : R.depth y = d := by omega
    have off := reserve R (x:=x) (a:=a) (by omega) c
    let shared := fun u => d+1 ≤ u ∧ ∃ v, F R u x c = F R v y c
    by_cases some : ∃ u, u ≤ a ∧ shared u
    · obtain ⟨i,ia,⟨di,j,eq⟩,last⟩ := last_true shared some
      have ij : i<j := by
        by_cases h : j≤i
        · exact False.elim (miss (.game h move) eq.symm)
        omega
      have lift := step (R:=R) ia x c
      have ylo : F R j y c < j+d+c := by omega
      obtain ⟨m,s,p,q,r⟩ := ih (a:=j) dy (by omega) ylo
      have rel : a ≤ i + d + c + j - F R j y c := by
        by_cases ja : j≤a
        · have cnt := pack (r:=a-i) (s:=a-j) (w:=F R j y c+1) (z:=a+d+1+c)
              (fun u => F R (i+1+u) x c) (fun v => F R (j+1+v) y c)
              (fun e => strict (by omega) x c) (fun e => strict (by omega) y c)
              (by
                intro u l
                have h := strict (R:=R) (i:=i) (a:=i+1+u) (by omega) x c
                have t := step (R:=R) (i:=i+1+u) (a:=a) (by omega) x c
                omega)
              (by
                intro u l
                have h := strict (R:=R) (i:=j) (a:=j+1+u) (by omega) y c
                have t := ceiling R (j+1+u) y c
                omega)
              (fun u l v _ e => last (i+1+u) (by omega) (by omega) ⟨by omega,_,e⟩)
          omega
        · have h := reserve R (x:=y) (a:=j) (by omega) c
          omega
      refine ⟨m+1,by omega,by omega,by omega,?_⟩
      rw [show d+1-(m+1) = d-m by omega,Nat.succ_mul]
      omega
    · have cnt := pack (r:=a-d) (s:=a+1-d) (w:=c+d) (z:=a+d+1+c)
          (fun u => F R (d+1+u) x c) (fun v => F R (d+v) y c)
          (fun e => strict (by omega) x c) (fun e => strict (by omega) y c)
          (by
            intro u l
            have h := reserve R (x:=x) (a:=d+1+u) (by omega) c
            have t := step (R:=R) (i:=d+1+u) (a:=a) (by omega) x c
            omega)
          (by
            intro u l
            have h := reserve R (x:=y) (a:=d+u) (by omega) c
            have t := ceiling R (d+u) y c
            omega)
          (fun u l v _ e => some ⟨d+1+u,by omega,by omega,_,e⟩)
      refine ⟨1,by omega,by omega,by omega,?_⟩
      rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.one_mul]
      omega

theorem product (u v : Nat) : 4*(u*v) ≤ (u+v)*(u+v) := by
  have h : u*v + u*v ≤ u*u + v*v := by
    rcases Nat.le_total u v with l|l
    · have := Nat.mul_le_mul_left (v-u) l
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm v u] at this
      have := Nat.mul_le_mul_left u l
      have := Nat.mul_le_mul l l
      omega
    · have := Nat.mul_le_mul_left (u-v) l
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm v u] at this
      have := Nat.mul_le_mul_right v l
      have := Nat.mul_le_mul l l
      omega
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm v u]
  omega

def cap (s : Nat) := (s+1)*(s+1)/4+1

theorem full (h : cap (R.depth x) ≤ a) (c : Nat) :
    F R a x c = a + R.depth x + c := by
  unfold cap at h
  have t := product (R.depth x) 1
  rw [Nat.mul_one] at t
  have hi := ceiling R a x c
  by_cases low : F R a x c < a + R.depth x + c
  · obtain ⟨m,_,p,_,v⟩ := deficit rfl (by omega) low
    have z := product (m+1) (R.depth x-m)
    rw [show m+1+(R.depth x-m)=R.depth x+1 by omega] at z
    omega
  · omega

end Many
