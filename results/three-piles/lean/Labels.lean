import Formula

/-! Three named piles. A move decreases each by at most one and decreases the total. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

def Step (a b c x y z : Nat) :=
  x≤a ∧ a≤x+1 ∧ y≤b ∧ b≤y+1 ∧ z≤c ∧ c≤z+1 ∧ x+y+z<a+b+c

def Low (a b c : Nat) := min a (min b c)
def Mid (a b c : Nat) := max (min a b) (min (max a b) c)
def High (a b c : Nat) := max a (max b c)

def label (a b c : Nat) := value (Low a b c) (Mid a b c) (High a b c)

theorem sorted (ab : a≤b) (bc : b≤c) : label a b c=value a b c := by
  unfold label
  congr 1 <;> simp only [Low,Mid,High] <;> omega

theorem order (a b c : Nat) : Low a b c≤Mid a b c ∧ Mid a b c≤High a b c := by
  unfold Low Mid High; omega

theorem total (a b c : Nat) : Low a b c+Mid a b c+High a b c=a+b+c := by
  unfold Low Mid High; omega

theorem sorted_move (m : Step a b c x y z) :
    Step (Low a b c) (Mid a b c) (High a b c) (Low x y z) (Mid x y z) (High x y z) := by
  unfold Step at *
  rw [total,total]
  unfold Low Mid High
  omega

theorem reorder (a b c : Nat) : label b a c=label a b c ∧ label a c b=label a b c := by
  unfold label
  constructor <;> congr 1 <;> simp only [Low,Mid,High] <;> omega

def offers (a b c n : Nat) := ∃ x y z, Step a b c x y z ∧ label x y z=n

theorem swap12 : offers b a c i ↔ offers a b c i := by
  unfold offers
  constructor
  · rintro ⟨x,y,z,m,v⟩
    exact ⟨y,x,z,by unfold Step at *; omega,(reorder x y z).1.trans v⟩
  · rintro ⟨x,y,z,m,v⟩
    exact ⟨y,x,z,by unfold Step at *; omega,(reorder x y z).1.trans v⟩

theorem swap23 : offers a c b i ↔ offers a b c i := by
  unfold offers
  constructor
  · rintro ⟨x,y,z,m,v⟩
    exact ⟨x,z,y,by unfold Step at *; omega,(reorder x y z).2.trans v⟩
  · rintro ⟨x,y,z,m,v⟩
    exact ⟨x,z,y,by unfold Step at *; omega,(reorder x y z).2.trans v⟩

theorem offer_sort : offers (Low a b c) (Mid a b c) (High a b c) i ↔ offers a b c i := by
  have draw {x y z} (p : Low a b c=x) (q : Mid a b c=y) (r : High a b c=z)
      (s : offers x y z i ↔ offers a b c i) :
      offers (Low a b c) (Mid a b c) (High a b c) i ↔ offers a b c i := by
    rwa [p,q,r]
  have z : (a≤b ∧ b≤c) ∨ (b≤a ∧ a≤c) ∨ (a≤c ∧ c≤b) ∨ (b≤c ∧ c≤a) ∨
      (c≤a ∧ a≤b) ∨ (c≤b ∧ b≤a) := by omega
  rcases z with z|z|z|z|z|z
  · exact draw (x:=a) (y:=b) (z:=c) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) .rfl
  · exact draw (x:=b) (y:=a) (z:=c) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) swap12
  · exact draw (x:=a) (y:=c) (z:=b) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) swap23
  · exact draw (x:=b) (y:=c) (z:=a) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) (swap23.trans swap12)
  · exact draw (x:=c) (y:=a) (z:=b) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) (swap12.trans swap23)
  · exact draw (x:=c) (y:=b) (z:=a) (by unfold Low; omega) (by unfold Mid; omega)
      (by unfold High; omega) (swap12.trans (swap23.trans swap12))

end ThreePiles
