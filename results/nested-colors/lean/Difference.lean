import Marked
import Sample
namespace Nested.Side
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def label (k : Nat) (x : Trio) :=
  if k≤8 then digit k x else digit 8 (project3 k x)

theorem good {k : Nat} (hk : 4≤k) : Good k (label k) := by
  by_cases l : k≤8
  · have g : label k=digit k := by funext x;simp [label,l]
    rw [g];exact entries k (tested k hk l)
  · have g : label k=(fun x => digit 8 (project3 k x)) := by funext x;simp [label,l]
    rw [g];exact extend (by omega) (entries 8 t8)

def before : Trio := ⟨2,5,1⟩
def after (k : Nat) : Trio := ⟨4,6,k-1⟩

theorem marks {k : Nat} (hk : 4≤k) :
    label k before=4 ∧ label k (after k)=5 := by
  by_cases l : k≤8
  · rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      decide +kernel
  have a : project3 k before=before := by
    simp [before,project3,shrink,show ¬1+2≥k by omega]
  have b : project3 k (after k)=after 8 := by
    simp [after,project3,shrink,show k-1+2≥k by omega];omega
  simp only [label,if_neg l,a,b]
  decide +kernel

theorem plus {k : Nat} (hk : 4≤k) :
    shift 1 (board k before)=board k (after k) := by
  simp [shift,board,before,after]
  omega

theorem lone {k : Nat} (hk : 4≤k) :
    length (board k before)=3 ∧ length (board k (after k))=5 := by
  let u : Board := [(1,k-4)]
  let v : Board := (5,0)::u
  have a : lo u=0 := by
    unfold u lo
    simp [level,maxVal,first,divide,mass,cap]
  have b : lo v≤2 := by
    obtain ⟨c,d,g,h,q⟩ := hit_lo (x:=v) (by simp [v])
    have t : (c=[(5,0)] ∧ d=u) ∨ (c=v ∧ d=[]) := by
      unfold v u at *
      cases c with
      | nil => contradiction
      | cons i c =>
        cases c with
        | nil => simp at g;obtain ⟨rfl,rfl⟩ := g;left;exact ⟨rfl,rfl⟩
        | cons j c =>
          simp at g;obtain ⟨rfl,rfl,rfl,rfl⟩ := g;right;exact ⟨rfl,rfl⟩
    apply Classical.byContradiction;intro n
    have s := Nat.mul_le_mul_right (cap c+1) (show 3≤lo v by omega)
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [a,cap,mass] at q s;omega
    · have e : lo []=0 := by simp [lo,level]
      simp only [e,v,u,cap,mass] at q s;omega
  have d0 : lo []=0 := by simp [lo,level]
  have x0 : board k before=[(2,1),(5,0)]++u := rfl
  have p := lower [(2,1),(5,0)] u (by simp)
  have j := upper [(2,1),(5,0)] u (by simp)
  rw [← x0] at p j
  simp only [a,cap,mass] at p j
  have e : lo (board k before)≤1 := by
    obtain ⟨c,d,g,h,q⟩ := hit_lo (x:=board k before) (by simp [board])
    apply Classical.byContradiction;intro n
    have s := Nat.mul_le_mul_right (cap c+1) (show 2≤lo (board k before) by omega)
    cases c with
    | nil => contradiction
    | cons i c =>
      cases c with
      | nil =>
        have t : i=(2,1) ∧ d=v := by simpa [board,before,v,u] using g.symm
        obtain ⟨rfl,rfl⟩ := t
        simp only [cap,mass] at q s;omega
      | cons l c =>
        cases c with
        | nil =>
          have t : i=(2,1) ∧ l=(5,0) ∧ d=u := by simpa [board,before,u] using g.symm
          obtain ⟨rfl,rfl,rfl⟩ := t
          simp only [a,cap,mass] at q s;omega
        | cons w c =>
          have t : i=(2,1) ∧ l=(5,0) ∧ w=(1,k-4) ∧ c=[] ∧ d=[] := by
            simpa [board,before] using g.symm
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := t
          simp only [d0,cap,mass] at q s;omega
  have z : length (board k before)=3 := by
    rw [formula,prediction]
    have := adjacent (board k before)
    omega
  rw [← plus hk,shift_length 1 _ (by simp [board]),z]
  decide

theorem counterexample {k : Nat} (hk : 4≤k) :
    shift 1 (board k before)=board k (after k) ∧
    length (board k before)=3 ∧ length (board k (after k))=5 ∧
    D k before 4%2=0 ∧ D k (after k) 4%2=1 := by
  have g := good hk
  have a := (good_iff g before 4 (by simp [Box,before];omega) (by decide)).mpr (marks hk).1
  have b := good_iff g (after k) 4 (by simp [Box,after];omega) (by decide)
  rw [(marks hk).2] at b
  exact ⟨plus hk,(lone hk).1,(lone hk).2,a,by omega⟩

end Nested.Side
