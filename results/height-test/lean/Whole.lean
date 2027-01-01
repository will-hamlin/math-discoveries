import Clip
namespace Heights
set_option maxHeartbeats 2100000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C)
variable {P : Board ι → Prop} {d : Nat}

theorem moved {x y : Board ι} (m : Move s S x y) {n : Nat} (l : n≤H s y) :
    Move s S (peel s x n) (peel s y n) := by
  obtain ⟨u,b,g⟩ := m
  refine ⟨u,b,?_⟩
  intro i
  have v := Nat.mul_le_mul_right (s.w i) l
  have := (rank s y).1 i
  have := g i
  unfold peel;omega

theorem different (h : Outcome s S P) (test : Check s P d (C+1)) {x y : Board ι}
    (m : Move s S x y) : H s x%d≠H s y%d := by
  intro w
  have l := monotone s S m
  have a := lowered s x l
  have e := lowered s y (Nat.le_refl _)
  have z := moved s S m (Nat.le_refl _)
  apply barrier s S h test z (by omega)
  have p := Nat.mod_add_div (H s x) d
  have q := Nat.mod_add_div (H s y) d
  exact ⟨H s x/d-H s y/d,by rw [Nat.mul_sub];omega⟩

theorem lower_value (h : Outcome s S P) (test : Check s P d (C+1)) (p : 0<d)
    (x : Board ι) (j : Nat) (u : j<H s x%d) :
    ∃ y,Move s S x y ∧ H s y%d=j := by
  let n := d*(H s x/d)+j
  have a := Nat.mod_add_div (H s x) d
  have q := Nat.mod_lt (H s x) p
  have l : n≤H s x := by unfold n;omega
  have t := lowered s x l
  have g := cap_bound s S h test
  have r : n+H s x%d=H s x+j := by unfold n;omega
  obtain ⟨y,m,e⟩ := base_case s S h test (peel s x n) (by omega) (by omega) (by omega)
  have v := shifted s S m n
  rw [restored s x l] at v
  refine ⟨_,v,?_⟩
  rw [raised,e,Nat.zero_add]
  unfold n
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem certificate (h : Outcome s S P) (test : Check s P d (C+1)) (p : 0<d) :
    Grundy s S (fun x => H s x%d) :=
  ⟨fun _ _ m => different s S h test m,lower_value s S h test p⟩

/-- A finite list covering every index. Duplicates do no harm. -/
structure Cover (ι : Type) where
  items : List ι
  full : ∀ i,i∈items

def weight (l : List ι) (x : Board ι) := (l.map x).sum

theorem sum_move (l : List ι) (x y u : Board ι) (g : ∀ i,x i=y i+u i) :
    weight l x=weight l y+weight l u := by
  induction l with
  | nil => simp [weight]
  | cons a l ih => simp only [weight,List.map_cons,List.sum_cons,g] at *;omega

theorem positive (l : List ι) (u : Board ι) (i : ι) (a : i∈l) (p : 0<u i) :
    0<weight l u := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    simp only [weight,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|b
    · omega
    · have := ih b;unfold weight at *;omega

theorem drops (I : Cover ι) {x y : Board ι} (m : Move s S x y) :
    weight I.items y<weight I.items x := by
  obtain ⟨u,b,g⟩ := m
  obtain ⟨i,j⟩ := S.nonzero u b
  have := positive I.items u i (I.full i) j
  rw [sum_move I.items x y u g];omega

def Loss (I : Cover ι) (x : Board ι) : Prop :=
  ∀ y,Move s S x y → ¬Loss I y
termination_by weight I.items x
decreasing_by exact drops s S I (by assumption)

theorem recursive (I : Cover ι) : Outcome s S (Loss s S I) := by
  intro x;rw [Loss]

theorem zero_label (I : Cover ι) {f : Board ι → Nat} (g : Grundy s S f)
    (x : Board ι) : Loss s S I x ↔ f x=0 := by
  induction e : weight I.items x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [Loss]
    constructor
    · intro a
      by_cases j : f x=0
      · exact j
      obtain ⟨y,m,q⟩ := g.2 x 0 (by omega)
      have v := drops s S I m
      exact False.elim (a y m ((ih _ (show weight I.items y<n by omega) y rfl).mpr q))
    · intro p y m b
      have v := drops s S I m
      have j := (ih _ (show weight I.items y<n by omega) y rfl).mp b
      exact g.1 x y m (by omega)

theorem finite_test (I : Cover ι) (p : 0<d) :
    Check s (Loss s S I) d (C+1) ↔ ∀ x,Loss s S I x ↔ d ∣ H s x := by
  constructor
  · intro t x
    have g := certificate s S (recursive s S I) t p
    exact (zero_label s S I g x).trans Nat.dvd_iff_mod_eq_zero.symm
  · exact fun w x _ => w x

theorem full_game (I : Cover ι) (p : 0<d) :
    Check s (Loss s S I) d (C+1) ↔ Grundy s S (fun x => H s x%d) := by
  constructor
  · exact fun t => certificate s S (recursive s S I) t p
  · intro g x _
    exact (zero_label s S I g x).trans Nat.dvd_iff_mod_eq_zero.symm

end Heights
