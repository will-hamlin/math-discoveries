import Memory

/-! What remains of the history when looking only for values below B.
There are 72 recent columns, then 12 sets of older observations. -/
namespace StarKayles

def view (g : Row) (n s t z : Nat) : Prop :=
  if t<72 then g s (n-1-t)=z
  else ∃ i, i+73≤n ∧ i%12=t-72 ∧ g s i=z

structure Same (g : Row) (k B n m : Nat) : Prop where
  large : 73≤n
  large' : 73≤m
  residue : n%12=m%12
  obs : ∀ s, s≤k → ∀ t, t<84 → ∀ z, z<B → (view g n s t z ↔ view g m s t z)

variable {g : Row} {k B n m s z : Nat}

theorem repeat_view (g : Row) (k B : Nat) :
    ∃ n m, n<m ∧ Same g k B n m := by
  have init : Unbounded (fun i => 73≤i) := fun n => ⟨n+73,by omega,by omega⟩
  obtain ⟨S,inf,large,res⟩ := choose_many init (fun i t => i%12=t) 12
  obtain ⟨T,more,inc,matchall⟩ := choose_cube inf (view g) (k+1) 84 B
  obtain ⟨n,_,u⟩ := more 0
  obtain ⟨m,l,v⟩ := more (n+1)
  have a := inc n u
  have b := inc m v
  exact ⟨n,m,l,large n a,large m b,
    (res _ _ a b (m%12) (by omega)).mpr rfl,
    fun s h => matchall n m u v s (by omega)⟩

theorem Same.swap (h : Same g k B n m) : Same g k B m n :=
  ⟨h.large',h.large,h.residue.symm,
    fun a b c d e f => (h.obs a b c d e f).symm⟩

theorem Same.near (h : Same g k B n m) (hs : s≤k) (hz : z<B)
    {t : Nat} (ht : t<72) : g s (n-1-t)=z ↔ g s (m-1-t)=z := by
  simpa only [view,if_pos ht] using h.obs s hs t (by omega) z hz

theorem Same.far (h : Same g k B n m) (hs : s≤k) (hz : z<B)
    {i : Nat} (hi : i+73≤n) (e : g s i=z) :
    ∃ j, j+73≤m ∧ j%12=i%12 ∧ g s j=z := by
  have t := h.obs s hs (72+i%12) (by omega) z hz
  simp only [view,if_neg (show ¬72+i%12<72 by omega),
    show 72+i%12-72=i%12 by omega] at t
  exact t.mp ⟨i,hi,rfl,e⟩

def Current (g : Row) (k B n m : Nat) :=
  ∀ s, s≤k → ∀ z, z<B → (g s n=z ↔ g s m=z)

theorem Same.advance (h : Same g k B n m) (now : Current g k B n m)
    (hs : s≤k) {t : Nat} (ht : t<84) (hz : z<B)
    (v : view g (n+1) s t z) : view g (m+1) s t z := by
  have a := h.large
  have b := h.large'
  have r := h.residue
  unfold view at *
  split at v <;> rename_i hv
  · rw [if_pos hv]
    cases t with
    | zero => exact (now s hs z hz).mp (by simpa using v)
    | succ t =>
      rw [show n+1-1-(t+1)=n-1-t by omega] at v
      rw [show m+1-1-(t+1)=m-1-t by omega]
      exact (h.near hs hz (by omega : t<72)).mp v
  · rw [if_neg hv]
    obtain ⟨i,hi,eq,e⟩ := v
    by_cases old : i+73≤n
    · obtain ⟨j,hj,tj,u⟩ := h.far hs hz old e
      exact ⟨j,by omega,tj.trans eq,u⟩
    · refine ⟨m-1-71,by omega,by omega,?_⟩
      apply (h.near hs hz (by decide : 71<72)).mp
      rw [show n-1-71=i by omega,e]

theorem Same.step (h : Same g k B n m) (now : Current g k B n m) :
    Same g k B (n+1) (m+1) := by
  have a := h.large
  have b := h.large'
  have r := h.residue
  refine ⟨by omega,by omega,by omega,?_⟩
  intro s hs t ht z hz
  exact ⟨h.advance now hs ht hz,
    h.swap.advance (fun i e j f => (now i e j f).symm) hs ht hz⟩

end StarKayles
