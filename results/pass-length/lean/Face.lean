import Nim

namespace Pass.Nim
open Seven.Clock
set_option maxHeartbeats 1800000

abbrev State := Piles × Nat × Nat

def near (x : Piles) (p q : Nat) : List State :=
  (if 0<p then [(x,p-1,q)] else []) ++
  (if 0<q then [(x,p,q-1)] else []) ++
  (if 0<p ∧ 0<q then [(x,p-1,q-1)] else []) ++
  (one x).map (fun y => (y,p,q)) ++
  (if 0<p then (one x).map (fun y => (y,p-1,q)) else []) ++
  (if 0<q then (one x).map (fun y => (y,p,q-1)) else []) ++
  (two x).map (fun y => (y,p,q))

noncomputable def val (u : State) := face u.1 u.2.1 u.2.2
noncomputable def options (x : Piles) (p q : Nat) (j : Nat) :=
  ∃ z ∈ near x p q,val z=j

theorem one_def (x y : Piles) : nim.joint x y ↔ y∈one x := Iff.rfl
theorem two_def (x y : Piles) : nim.alone x y ↔ y∈two x := Iff.rfl

theorem near_law (x : Piles) (p q : Nat) : Rule (options x p q) (face x p q) := by
  have h : options x p q=nim.opt (pile p x) q := by
    funext j; apply propext
    cases p <;> cases q <;>
      simp [Arena.opt,options,near,List.mem_map,one,two,pile,or_and_right,
        exists_or, val,face,D,one_def,two_def] <;>
      grind
  rw [h]
  exact nim.law (pile p x) q

theorem below {x : Piles} {p q : Nat} {z : State} (g : z ∈ near x p q) :
    mass z.1 ≤ mass x ∧ z.2.1≤p ∧ z.2.2≤q ∧
    p≤z.2.1+1 ∧ q≤z.2.2+1 ∧ mass z.1+z.2.1+z.2.2 < mass x+p+q := by
  rcases z with ⟨y,a,b⟩
  have l : y ∈ one x → mass y+1 = mass x := fun r => (one_less r).1
  have t : y ∈ two x → mass y+2 = mass x := fun r => (two_less r).1
  cases p <;> cases q <;> simp [near] at g ⊢ <;> grind (splits := 36)

def flip (u : State) : State := (u.1,u.2.2,u.2.1)
def bump (u : State) : State := (u.1,u.2.1+2,u.2.2+2)

theorem flip_mem {x : Piles} {p q : Nat} {z : State} (g : z ∈ near x p q) :
    flip z ∈ near x q p := by
  rcases z with ⟨y,a,b⟩
  cases p <;> cases q <;> simp [near,flip] at g ⊢ <;> grind

theorem bump_near (x : Piles) (p q : Nat) (p0 : 0<p) (q0 : 0<q) :
    near x (p+2) (q+2)=(near x p q).map bump := by
  cases p <;> cases q <;> simp_all [near,bump,Function.comp_def]

end Pass.Nim
