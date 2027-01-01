import Length
namespace Seven.Clock
set_option maxHeartbeats 2000000

theorem smaller {X Y : Nat → Prop} {r s k : Nat} (hr : Rule X r) (hs : Rule Y s)
    (xy : ∀ j, X j → ∃ l, Y l ∧ min j k=min l k)
    (yx : ∀ l, Y l → ∃ j, X j ∧ min j k=min l k)
    (low : r≤k) (lt : r<s) : False := by
  by_cases a : r%2=0
  · obtain ⟨l,q,t⟩ := hs.next (by omega)
    obtain ⟨j,m,h⟩ := yx _ q
    have := hr.delay a _ m
    omega
  obtain ⟨j,q,t⟩ := hr.next (by omega)
  obtain ⟨l,m,h⟩ := xy _ q
  by_cases b : s%2=0
  · have := hs.delay b _ m; omega
  have := hs.hurry (by omega) _ m (by omega)
  omega

theorem truncate {X Y : Nat → Prop} {r s k : Nat} (hr : Rule X r) (hs : Rule Y s)
    (xy : ∀ j, X j → ∃ l, Y l ∧ min j k=min l k)
    (yx : ∀ l, Y l → ∃ j, X j ∧ min j k=min l k) :
    min r (k+1)=min s (k+1) := by
  have a := smaller hr hs xy yx
  have b := smaller (k:=k) hs hr (fun l hl => by
    obtain ⟨j,m,v⟩ := yx l hl; exact ⟨j,m,v.symm⟩)
    (fun j hj => by obtain ⟨l,m,v⟩ := xy j hj; exact ⟨l,m,v.symm⟩)
  by_cases e : r≤k ∧ r<s
  · exact False.elim (a e.1 e.2)
  by_cases u : s≤k ∧ s<r
  · exact False.elim (b u.1 u.2)
  omega

theorem proj {x y : Board} {g h : Nat} (m : exactTwo x g y h) : moore x y := by
  unfold exactTwo unit at m
  exact ⟨m.1,by omega⟩

theorem lift {x y : Board} {g : Nat} (m : moore x y) (hi : x.f<g) :
    ∃ h, exactTwo x g y h := by
  unfold moore at m
  have t := m.1.2.2.2.2.2.2.2
  unfold unit at t
  rcases m.2 with h|h
  · exact ⟨g-1,m.1,by unfold unit; omega⟩
  exact ⟨g,m.1,by unfold unit; omega⟩

theorem can_move {x : Board} {g : Nat} (s : ordered x) (h : x.f≤g) (q : 0<x.f) :
    0 < R x g := by
  have positive (y : Board) (m : exactTwo x g y (g-1)) : 0<R x g := by
    by_cases z : R x g%2=0
    · have := (re x g).delay z _ ⟨y,g-1,m,rfl⟩; omega
    omega
  by_cases a : x.e<x.f
  · apply positive {x with f:=x.f-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega
  have pos (y : Board) (m : exactTwo x g y g) : 0<R x g := by
    by_cases z : R x g%2=0
    · have := (re x g).delay z _ ⟨y,g,m,rfl⟩; omega
    omega
  -- Reduce the two leftmost piles in the last tied block.
  have c : x.a=x.f ∨ x.a<x.f ∧ x.b=x.f ∨ x.b<x.f ∧ x.c=x.f ∨
      x.c<x.f ∧ x.d=x.f ∨ x.d<x.f := by unfold ordered at s; omega
  rcases c with c|c|c|c|c
  · apply pos {x with a:=x.a-1, b:=x.b-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega
  · apply pos {x with b:=x.b-1, c:=x.c-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega
  · apply pos {x with c:=x.c-1, d:=x.d-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega
  · apply pos {x with d:=x.d-1, e:=x.e-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega
  · apply pos {x with e:=x.e-1, f:=x.f-1}
    simp only [exactTwo,drops,unit,ordered,weight] at s ⊢
    omega

theorem cut (x : Board) (g : Nat) (s : ordered x) (ord : x.f≤g) :
    min (R x g) ((weight x+g-1)/2) = min (D x) ((weight x+g-1)/2) := by
  induction eq : weight x+g using Nat.strongRecOn generalizing x g with
  | ind n ih =>
    by_cases v : n<3
    · omega
    let k := (n-3)/2
    have p : (n-1)/2=k+1 := by unfold k; omega
    rw [p]
    have sub {y : Board} {h : Nat} (m : exactTwo x g y h) :
        min (R y h) k = min (D y) k := by
      have q := m.2.2.2.2
      have u := ih (weight y+h) (by omega) y h m.1.2.1 m.2.2.1 rfl
      have b : (weight y+h-1)/2=k := by unfold k; omega
      rwa [b] at u
    by_cases tie : x.f=g
    · have le := lower x s
      have dg : k+1 ≤ D x := by unfold k; omega
      have xf : 0<x.f := by simp only [ordered,weight] at s eq; omega
      obtain ⟨_,⟨y,h,m,rfl⟩,t⟩ := (re x g).next (can_move s ord xf)
      have u := sub m
      have lo := lower y m.1.2.1
      have d : k≤D y := by
        unfold exactTwo drops unit at m
        unfold k
        omega
      omega
    apply truncate (re x g) (dm x)
    · rintro _ ⟨y,h,m,rfl⟩; exact ⟨_,⟨y,proj m,rfl⟩,sub m⟩
    · rintro _ ⟨y,m,rfl⟩
      obtain ⟨h,w⟩ := lift m (show x.f<g by omega)
      exact ⟨_,⟨y,h,w,rfl⟩,sub w⟩

theorem odd (x : Board) (g : Nat) (s : ordered x) (ord : x.f≤g)
    (o : (weight x+g)%2=1) : R x g = min (D x) ((weight x+g)/2) := by
  have h := cut x g s ord
  have v := r_limit x g
  omega

end Seven.Clock
