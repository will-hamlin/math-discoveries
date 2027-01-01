import Digits
namespace Nested.Side
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000

/-- At k≥8 collapse blue counts 5 through k−3 into a single column. -/
def shrink (k n : Nat) := if n+2≥k then n+8-k else min n 5
def project3 (k : Nat) (x : Trio) : Trio := ⟨x.red,x.green,shrink k x.blue⟩
def lift3 (k : Nat) (y : Trio) : Trio :=
  ⟨y.red,y.green,if y.blue≥6 then y.blue+k-8 else y.blue⟩

theorem inside {k : Nat} (_h : 8≤k) {x : Trio} (b : Box k x) : Box 8 (project3 k x) := by
  simp only [Box,project3,shrink] at *
  split <;> omega

theorem forward {k : Nat} (_h : 8≤k) {x y : Trio} (b : Box k x) (m : Step k x y) :
    Step 8 (project3 k x) (project3 k y) ∨ (project3 k x).blue=5 := by
  simp only [Box,Step,total,project3,shrink] at *
  split <;> split <;> omega

theorem reverse {k : Nat} (h : 8≤k) {x y : Trio} (b : Box k x) (m : Step 8 (project3 k x) y) :
    Step k x (lift3 k y) ∧ project3 k (lift3 k y)=y := by
  have z := closed (inside h b) m
  obtain ⟨a,d,c⟩ := y
  simp only [Box,Step,total,project3,shrink,lift3,Trio.mk.injEq] at *
  constructor
  · split at m <;> split <;> omega
  · refine ⟨trivial,trivial,?_⟩
    split <;> split <;> omega

def Good (k : Nat) (f : Trio → Nat) := ∀ x, Box k x →
  (f x≤4 → ∀ y,Step k x y → f y≠f x) ∧
  ∀ i,i≤4 → i<f x → ∃ y,Step k x y ∧ f y=i

theorem entries (k : Nat) (e : test k=true) : Good k (digit k) := by
  intro x h
  have v : x∈stateList 5 7 k := (state_iff _ _ _ _).mpr (by unfold Box at h;omega)
  have g := List.all_eq_true.mp e x v
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff,
    Bool.not_eq_true',List.contains_iff_mem,List.mem_map,
    List.all_eq_true,List.mem_range,child_iff] at g
  constructor
  · intro p y m u
    rcases g.1 with t|t
    · omega
    · have d : (List.map (digit k) (children k x)).contains (digit k x)=true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨y,(child_iff _ _ _).mpr m,u⟩)
      rw [t] at d;contradiction
  · intro i _ t
    exact g.2 i t

theorem empty_band :
    (stateList 5 7 8).all (fun x => decide (x.blue=5 → digit 8 x=5))=true := by
  decide +kernel

theorem middle {x : Trio} (b : Box 8 x) (e : x.blue=5) : digit 8 x=5 := by
  have v : x∈stateList 5 7 8 := (state_iff _ _ _ _).mpr (by unfold Box at b;omega)
  exact of_decide_eq_true (List.all_eq_true.mp empty_band x v) e

theorem extend {k : Nat} (h : 8≤k) (q : Good 8 (digit 8)) :
    Good k (fun x => digit 8 (project3 k x)) := by
  intro x p
  dsimp only
  have a := q _ (inside h p)
  constructor
  · intro low y m
    rcases forward h p m with g|g
    · exact a.1 low _ g
    · have := middle (inside h p) g;omega
  · intro i l u
    obtain ⟨y,m,t⟩ := a.2 i l u
    obtain ⟨f,r⟩ := reverse h p m
    exact ⟨_,f,by rw [r];exact t⟩

end Nested.Side
