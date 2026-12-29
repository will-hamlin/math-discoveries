import Build

/-! Choose every block width and bound three times its cost. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {p t m k n : Nat}

def rate (p : Nat) := 20*p+96

theorem scale {c r : Nat} (a : 2≤t) (u : m+t≤k) (l : p*t<m+t)
    (v : m+t≤(p+1)*t) (h : 28≤p) (h' : p<56)
    (c1 : (p-1)/3-1≤c) (c2 : c≤(p-1)/3)
    (e : r+c=p+2) (w : k<m+c*t ∨ m+c*t+t≤k) :
    Fits t m k (c*t) (r*t) ∧
    3*(t+(m+c*t)+(8*(r*t)+1))≤rate p*t := by
  have bound (i j : Nat) (f : i≤j) := Nat.mul_le_mul_right t f
  have hc := bound (3*c+1) p (by omega)
  have hd := bound c r (by omega)
  have hr := bound (p+c+1) (8*r) (by omega)
  have hs := bound (8+r) (4*c) (by omega)
  have hk := bound (3*(p+2+c+8*r)) (rate p) (by unfold rate; omega)
  have hv := congrArg (fun i => i*t) e
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hc hr hs hk hv v
  exact ⟨⟨a,u,by omega,w,hd,by omega,by omega,by omega⟩,by omega⟩

theorem block_width (h : 224<n) :
    ∃ e, 8≤2^e ∧ 28*2^e<n ∧ n≤56*2^e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤448
    · exact ⟨3,by decide,by omega,by omega⟩
    obtain ⟨e,a,b,c⟩ := ih ((n+1)/2) (by omega) (by omega)
    exact ⟨e+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega,
      by rw [Nat.pow_succ]; omega⟩

theorem layout (a : 8≤t) (u : m+t≤k) (lo : p*t<m+t) (hi : m+t≤(p+1)*t)
    (p1 : 28≤p) (p2 : p<56) :
    ∃ c r, Fits t m k (c*t) (r*t) ∧
      3*(t+(m+c*t)+(8*(r*t)+1))≤rate p*t := by
  let h := (p-1)/3
  by_cases danger : k<m+h*t
  · exact ⟨h,p+2-h,scale (by omega) u lo hi p1 p2 (by unfold h; omega)
      (by unfold h; omega) (by unfold h; omega) (.inl danger)⟩
  · have v : h*t=(h-1)*t+t := by
      have eq : h-1+1=h := by unfold h; omega
      have z := congrArg (fun x => x*t) eq
      simpa [Nat.add_mul] using z.symm
    exact ⟨h-1,p+2-(h-1),scale (by omega) u lo hi p1 p2 (by unfold h; omega)
      (by unfold h; omega) (by unfold h; omega) (.inr (by omega))⟩

theorem interval {e : Nat} (w : 8≤2^e) (u : m+2^e≤k)
    (l : p*2^e<m+2^e) (v : m+2^e≤(p+1)*2^e) (a : 28≤p) (b : p<56) :
    Offers m (m+2^e) k (rate p*2^e) := by
  obtain ⟨c,r,f,x⟩ := layout w u l v a b
  exact cheaper (assemble (four e) (eight e) f ⟨c,rfl⟩ ⟨r,rfl⟩) x

end
end StoneValues.Linear
