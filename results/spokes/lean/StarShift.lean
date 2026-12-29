import StarBounds

/-! A finite certificate across the spoke count, using blocks of 16.
At a boundary the cuts through the root supply all smaller numbers. -/
namespace Spokes.Star
open StarKayles

def Past (a n z : Nat) := ∃ t, t<16*a ∧ grundy t n=z

def Cache (N a p : Nat) :=
  ∀ n, n≤N → ∀ z, 16*a≤z → (Past a n z ↔ Past (a+p) n (z+16*p))

variable {N a p s n z : Nat}

theorem past_lt (h : Past a n z) : z<16*a+n := by
  obtain ⟨t,l,rfl⟩ := h
  have := top t n
  omega

theorem repeat_past (N : Nat) :
    ∃ a p, 0<p ∧ a+p≤2^((N+1)*N) ∧ Cache N a p := by
  obtain ⟨a,b,l,u,eq⟩ := repeat_box (fun x j r => Past x j (16*x+r)) (N+1) N
  refine ⟨a,b-a,by omega,by omega,?_⟩
  intro n hn z hz
  by_cases enough : z<16*a+N
  · have f := eq n (by omega) (z-16*a) (by omega)
    rw [show 16*a+(z-16*a)=z by omega] at f
    rwa [show a+(b-a)=b by omega,show z+16*(b-a)=16*b+(z-16*a) by omega]
  · constructor <;> intro t <;> have := past_lt t <;> omega

def Shifted (a p s n : Nat) :=
  ∀ t, 16*a≤t → ∀ j, j≤n → t+j<s+n → grundy (t+16*p) j=grundy t j+16*p

theorem match_options (h : Cache N a p) (hn : n≤N) (hs : 16*a≤s)
    (prior : Shifted a p s n) (hz : 16*a≤z) :
    accepts grundy s n z ↔ accepts grundy (s+16*p) n (z+16*p) := by
  constructor
  · rintro (⟨r,l,e⟩|⟨r,j,l,d,e⟩|⟨i,j,d,w,l,e⟩)
    · by_cases u : r<16*a
      · obtain ⟨t,v,f⟩ := (h n hn z hz).mp ⟨r,u,e⟩
        exact .inl ⟨t,by omega,f⟩
      exact .inl ⟨r+16*p,by omega,by rw [prior r (by omega) n (by omega) (by omega),e]⟩
    · rw [grundy_center] at e
      exact .inr (.inl ⟨r+16*p,j,by omega,d,by rw [grundy_center,add_xor,e]⟩)
    · refine .inr (.inr ⟨i,j,d,w,l,?_⟩)
      rw [prior s hs i (by omega) (by omega),add_xor,e]
  · rintro (⟨r,l,e⟩|⟨r,j,l,d,e⟩|⟨i,j,d,w,l,e⟩)
    · by_cases u : r<16*(a+p)
      · obtain ⟨t,v,f⟩ := (h n hn z hz).mpr ⟨r,u,e⟩
        exact .inl ⟨t,by omega,f⟩
      have f := prior (r-16*p) (by omega) n (by omega) (by omega)
      rw [show r-16*p+16*p=r by omega] at f
      exact .inl ⟨r-16*p,by omega,by omega⟩
    · rw [grundy_center] at e
      have t := div_xor r j
      have f := add_xor (r-16*p) p j
      rw [show r-16*p+16*p=r by omega] at f
      exact .inr (.inl ⟨r-16*p,j,by omega,d,by rw [grundy_center]; omega⟩)
    · refine .inr (.inr ⟨i,j,d,w,l,?_⟩)
      rw [prior s hs i (by omega) (by omega),add_xor] at e
      omega

theorem lift_star (h : Cache N a p) (hs : 16*a≤s) (hn : n≤N) :
    grundy (s+16*p) n=grundy s n+16*p := by
  induction len : s+n using Nat.strongRecOn generalizing s n with
  | ind b ih =>
    have prior : Shifted a p s n := by
      intro t l i hi r
      exact ih _ (by omega) l (by omega : i≤N) rfl
    have a1 := band hs n
    have a2 := band (by omega : 16*(a+p)≤s+16*p) n
    by_cases u : grundy s n+16*p<grundy (s+16*p) n
    · have r := (mex (s+16*p) n).2 _ u
      exact False.elim ((mex s n).1 ((match_options h hn hs prior a1).mpr r))
    by_cases v : grundy (s+16*p) n<grundy s n+16*p
    · have r := (mex s n).2 (grundy (s+16*p) n-16*p) (by omega)
      have t := (match_options h hn hs prior (z:=grundy (s+16*p) n-16*p) (by omega)).mp r
      rw [show grundy (s+16*p) n-16*p+16*p=grundy (s+16*p) n by omega] at t
      exact False.elim ((mex (s+16*p) n).1 t)
    omega

theorem fixed_tails (N : Nat) :
    ∃ a p, 0<p ∧ a+p≤16*2^((N+1)*N) ∧
      ∀ n, n≤N → ∀ s, a≤s → grundy (s+p) n=grundy s n+p := by
  obtain ⟨a,p,l,u,h⟩ := repeat_past N
  exact ⟨16*a,16*p,by omega,by omega,fun _ hn _ hs => lift_star h hs hn⟩

end Spokes.Star
