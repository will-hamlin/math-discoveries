import Scale

/-! Account for neighboring blocks together. The factor three keeps all costs integral. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {p e n k : Nat}

def credit (p : Nat) := 10*(p-27)*(55-p)

theorem balance : ∀ j : Fin 56, 28≤j.val →
    credit j.val+rate j.val=926+credit (j.val-1) := by
  decide +kernel

theorem pay (w : 8≤2^e) (l : p*2^e<n) (v : n≤(p+1)*2^e) (a : 28≤p) (b : p<56)
    (u : n≤k) (prev : ∀ j, j≤28*2^e → j≤k → Offers 0 j k (926*j)) :
    ∃ cost, Offers 0 n k cost ∧ cost+credit p*2^e≤926*n := by
  induction p using Nat.strongRecOn generalizing n with
  | ind p ih =>
    have low : 28*2^e≤p*2^e := Nat.mul_le_mul_right _ a
    let m := n-2^e
    have eq : m+2^e=n := by unfold m; omega
    have lo : p*2^e<m+2^e := by omega
    have hi : m+2^e≤(p+1)*2^e := by omega
    have last := interval w (by omega : m+2^e≤k) lo hi a b
    rw [eq] at last
    have short : ∃ c, Offers 0 m k c ∧ c+credit (p-1)*2^e≤926*m := by
      rw [Nat.succ_mul] at hi
      by_cases r : p=28
      · subst p
        exact ⟨926*m,prev m (by omega) (by omega),by simp [credit]⟩
      have pt : (p-1)*2^e+2^e=p*2^e := by
        rw [←Nat.succ_mul,show (p-1).succ=p by omega]
      exact ih (p-1) (by omega) (n:=m) (by omega) (by rw [Nat.succ_mul]; omega)
        (by omega) (by omega) (by omega)
    obtain ⟨c,h,r⟩ := short
    have z : credit p+rate p=926+credit (p-1) := balance ⟨p,b⟩ a
    have zz := congrArg (fun x => x*2^e) z
    simp only [Nat.add_mul] at zz
    exact ⟨c+rate p*2^e,concat h last (Nat.le_refl _),by omega⟩

theorem spans (u : n≤k) : Offers 0 n k (926*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases s : n≤224
    · exact cheaper (few u s) (by omega)
    obtain ⟨e,w,l,v⟩ := block_width (by omega : 224<n)
    let p := (n-1)/2^e
    have pt : 0<2^e := by omega
    have p1 : 28≤p := (Nat.le_div_iff_mul_le pt).mpr (by omega)
    have p2 : p<56 := (Nat.div_lt_iff_lt_mul pt).mpr (by omega)
    have lo : p*2^e≤n-1 := (Nat.le_div_iff_mul_le pt).mp (Nat.le_refl _)
    have hi : n-1<(p+1)*2^e := (Nat.div_lt_iff_lt_mul pt).mp (by change p<p+1; omega)
    obtain ⟨c,r,o⟩ := pay w (by omega : p*2^e<n) (by omega) p1 p2 u
      (fun j hj t => ih j (by omega) t)
    exact cheaper r (by omega)

theorem price (k : Nat) (u : 0<k) : ∃ cost, Offers 0 k k cost ∧ cost+3*(k+2)≤930*k := by
  by_cases h : k≤224
  · exact ⟨_,few (Nat.le_refl _) h,by omega⟩
  · exact ⟨_,spans (Nat.le_refl _),by omega⟩

end
end StoneValues.Linear
