import Triangular

/-! Identify the two vertex sets. The last direct leaf on the left
becomes tip number two of the second branch on the right. -/
namespace StoneValues.Trees
open Node
noncomputable section

def dent (k : Nat) (i : Fin (k-1)) := if i.val=1 then 1 else stairs k i
abbrev West (k l : Nat) := Node (l+1) (dent k)
abbrev East (k l : Nat) := Node l (stairs k)
def west (k l : Nat) := link (l+1) (dent k)
def east (k l : Nat) := tree k l

variable {k l : Nat}
def hinge (a : 3≤k) : Fin (k-1) := ⟨1,by omega⟩
def extra (l : Nat) : Fin (l+1) := ⟨l,by omega⟩

theorem at_hinge (a : 3≤k) : stairs k (hinge a)=2 := rfl

theorem dent_le (k : Nat) (i : Fin (k-1)) : dent k i≤stairs k i := by
  unfold dent stairs
  split <;> omega

def into (i : Fin (k-1)) (j : Fin (dent k i)) : Fin (stairs k i) :=
  ⟨j.val,Nat.lt_of_lt_of_le j.isLt (dent_le k i)⟩

def swap (a : 3≤k) : West k l → East k l
  | hub => hub
  | sun i => if h : i.val<l then sun ⟨i.val,h⟩ else tip (hinge a) ⟨1,by rw [at_hinge]; decide⟩
  | branch i => branch i
  | tip i j => tip i (into i j)

def undo : East k l → West k l
  | hub => hub
  | sun i => sun ⟨i.val,by omega⟩
  | branch i => branch i
  | tip i j => if h : j.val<dent k i then tip i ⟨j.val,h⟩ else sun (extra l)

theorem left_inverse (a : 3≤k) (x : West k l) : undo (swap a x)=x := by
  cases x with
  | hub | branch => rfl
  | sun i =>
    rw [swap]
    split
    · rfl
    · next h =>
      have t : i=extra l := Fin.ext (by simp only [extra]; omega)
      subst i
      simp [undo,dent,hinge]
  | tip i j => simp [swap,undo,into]

theorem missing {i : Fin (k-1)} {j : Fin (stairs k i)} (a : 3≤k)
    (bad : ¬j.val<dent k i) : i=hinge a ∧ j.val=1 := by
  have hj := j.isLt
  unfold dent stairs at bad
  unfold stairs at hj
  split at bad
  · exact ⟨Fin.ext (by assumption),by omega⟩
  · omega

theorem right_inverse (a : 3≤k) (x : East k l) : swap a (undo x)=x := by
  cases x with
  | hub | branch => rfl
  | sun i => simp [undo,swap]
  | tip i j =>
    rw [undo]
    split
    · rfl
    · next h =>
      obtain ⟨u,e⟩ := missing a h
      subst i
      simp [swap,extra]
      exact Fin.ext e.symm

theorem inject (a : 3≤k) {x y : West k l} (e : swap a x=swap a y) : x=y := by
  rw [←left_inverse a x,←left_inverse a y,e]

theorem same_size (a : 3≤k) (l : Nat) :
    size (fun _ : West k l => True)=size (fun _ : East k l => True) := by
  let P := fun _ : West k l => True
  have nd : ((elems P).map (swap a)).Nodup := by
    apply List.pairwise_map.mpr
    exact (clean P).imp (fun h f => h (inject a f))
  have u : ∀ y : East k l, y∈(elems P).map (swap a) ↔ True := by
    intro y
    exact ⟨fun _ => trivial,fun _ =>
      List.mem_map.mpr ⟨undo y,inside.mpr trivial,right_inverse a y⟩⟩
  rw [same nd u,List.length_map]
  rfl

theorem parent_kept (a : 3≤k) (x : West k l) (t : x≠sun (extra l)) :
    parent (swap a x)=(parent x).map (swap a) := by
  cases x with
  | hub | branch | tip => rfl
  | sun i =>
    have h : i.val<l := by
      by_cases b : i.val<l
      · exact b
      · have e : i=extra l := Fin.ext (by simp only [extra]; omega)
        exact False.elim (t (congrArg sun e))
    simp [swap,h,parent]

theorem unchanged (a : 3≤k) (x y : West k l)
    (ex : x≠sun (extra l)) (ey : y≠sun (extra l)) :
    east k l (swap a x) (swap a y) ↔ west k l x y := by
  have one (v : Option (West k l)) (u : West k l) :
      v.map (swap a)=some (swap a u) ↔ v=some u := by
    cases v with
    | none => simp
    | some z => simp only [Option.map_some,Option.some.injEq]; exact ⟨inject a,congrArg _⟩
  simp only [east,tree,west,link,parent_kept a x ex,parent_kept a y ey,one]

theorem changed (a : 3≤k) (y : West k l) :
    (west k l (sun (extra l)) y ↔ y=hub) ∧
    (east k l (swap a (sun (extra l))) (swap a y) ↔ y=branch (hinge a)) := by
  refine ⟨sun_link _ _,?_⟩
  unfold east tree
  rw [swap,dif_neg (show ¬(extra l).val<l by simp [extra]),tip_link]
  exact ⟨fun e => inject a (y:=branch _) e,congrArg (swap a)⟩

end
end StoneValues.Trees
