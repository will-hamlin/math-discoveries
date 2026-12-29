import Game

/-! The Jenkyns–Mayberry arithmetic with the counts of hidden, free and remaining cards. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

def tri : Nat → Nat
  | 0 => 0
  | i+1 => tri i+i+1

theorem twice (i : Nat) : 2*tri i=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tri,Nat.succ_mul i,Nat.mul_succ i (i+1)]
    omega

variable {h i j d k : Nat}

theorem increasing (s : i≤j) : tri i≤tri j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases q : i=j+1
    · rw [q]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [show tri (j+1)=tri j+j+1 by rfl]; omega

def slot (h i : Nat) := tri i + (h-1-tri i)%(i+1)

def rating (h i n : Nat) := if h≤tri i then n else slot h i

theorem block (h i : Nat) : tri i≤slot h i ∧ slot h i<tri (i+1) := by
  unfold slot; rw [show tri (i+1)=tri i+i+1 by rfl]
  have : (h-1-tri i)%(i+1)<i+1 := Nat.mod_lt _ (by omega)
  omega

theorem small (b : tri i<h) : slot h i<h := by
  unfold slot
  have := Nat.mod_le (h-1-tri i) (i+1)
  omega

theorem same_block {u : Nat} (e : slot h i=slot u j) : i=j := by
  have a := block h i
  have b := block u j
  rcases Nat.lt_trichotomy i j with p|p|p
  · have := increasing (show i+1≤j by omega); omega
  · assumption
  · have := increasing (show j+1≤i by omega); omega

theorem same_slot {u : Nat} (p : tri i<u) (l : u≤h)
    (f : h≤u+i) (e : slot h i=slot u i) : h=u := by
  unfold slot at e
  have q := Nat.sub_mod_eq_zero_of_mod_eq (Nat.add_left_cancel e)
  rw [Nat.mod_eq_of_lt (by omega)] at q
  omega

theorem find_block (b : k<tri (i+1)) : ∃ j, j≤i ∧ tri j≤k ∧ k<tri (j+1) := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,Nat.zero_le _,b⟩
  | succ i ih =>
    by_cases t : k<tri (i+1)
    · obtain ⟨j,u,w,e⟩ := ih t
      exact ⟨j,by omega,w,e⟩
    · exact ⟨i+1,Nat.le_refl _,by omega,b⟩

theorem residue (v : k<h) (a : tri j≤k) (b : k<tri (j+1)) :
    let d := (h-1-k)%(j+1)
    d≤j ∧ d≤h ∧ tri j<h-d ∧ slot (h-d) j=k := by
  rw [show tri (j+1)=tri j+j+1 by rfl] at b
  let d := (h-1-k)%(j+1)
  have t : d<j+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have r : d≤h-1-k := Nat.mod_le _ _
  have e : (h-1-k-d)%(j+1)=0 :=
    Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
  refine ⟨by omega,by omega,by omega,?_⟩
  change slot (h-d) j=k
  unfold slot
  rw [show h-d-1-tri j=(h-1-k-d)+(k-tri j) by omega,
      Nat.add_mod,e,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  omega

theorem aim {n : Nat} (v : k<h) (a : k<rating h i n) :
    ∃ j d, j≤i ∧ d≤j ∧ d≤h ∧ (0<d ∨ j<i) ∧ tri j<h-d ∧ slot (h-d) j=k := by
  have top : k<tri (i+1) := by
    unfold rating at a
    split at a
    · have := increasing (show i≤i+1 by omega); omega
    · have := block h i; omega
  obtain ⟨j,l,x,y⟩ := find_block top
  let d := (h-1-k)%(j+1)
  obtain ⟨b,u,c,e⟩ := residue v x y
  refine ⟨j,d,l,b,u,?_,c,e⟩
  by_cases z : d=0
  · change slot (h-d) j=k at e
    rw [z,Nat.sub_zero] at e
    right
    apply Nat.lt_of_le_of_ne l
    intro w
    subst j
    rw [rating,if_neg (by omega)] at a
    omega
  · exact .inl (by omega)

end
end StoneValues.HiddenGame
