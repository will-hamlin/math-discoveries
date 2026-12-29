import Certify

/-! Specialize to two direct leaves and one branch of each size
from one to d. At every d≥6 the empty-board value is six. -/
namespace StoneValues.Trees
open Classical Graph Node Six
noncomputable section
variable {n : Nat} {w : Fin n → Nat} {d : Nat} {i : Fin n}

def Consecutive (w : Fin n → Nat) (d : Nat) :=
  Unique w ∧ ∀ z, (∃ i, w i=z) ↔ 1≤z ∧ z≤d
def shortList (d : Nat) := six.filter (fun x => decide (x≤d))
def missingOne (d i : Nat) := (shortList d).filter (fun x => decide (x≠i))

theorem listed (z d : Nat) : z ∈ shortList d ↔ (1≤z ∧ z≤d) ∧ z≤6 := by
  simp [shortList,six]
  omega

theorem forget (d i : Nat) : (missingOne d i).Sublist six :=
  (List.filter_sublist).trans List.filter_sublist

theorem hub_six (h : Consecutive w d) {z : Nat} (hz : z≤6) :
    (link 2 w).score (single hub)=z ↔ atSix (shortList d) 2=z := by
  have c : closed (single (hub : Node 2 w)) := ⟨rfl,by simp [single]⟩
  have s : size (loose (single (hub : Node 2 w)))=2 := by
    apply named (fun i => sun i)
    · intro i j e; cases e; rfl
    · intro x; cases x <;> simp [loose,single]
  have b : Brief (single (hub : Node 2 w)) (shortList d) := by
    refine ⟨(by decide : six.Nodup).sublist List.filter_sublist,?_⟩
    intro x
    rw [listed,←h.2]
    constructor
    · rintro ⟨⟨j,rfl⟩,u⟩
      exact ⟨j,⟨by simp [waiting,single],u⟩,rfl⟩
    · rintro ⟨j,⟨_,u⟩,rfl⟩; exact ⟨⟨_,rfl⟩,u⟩
  rw [small_score h.1 c b List.filter_sublist _ hz,s]

theorem after_six (h : Consecutive w d) {q : SetOf (Node 2 w)}
    (m : around 2 w i q) {z : Nat} (hz : z≤6) :
    (link 2 w).score q=z ↔ atSix (missingOne d (w i)) (2+size (tips i q))=z := by
  have b : Brief q (missingOne d (w i)) := by
    refine ⟨(by decide : six.Nodup).sublist (forget _ _),?_⟩
    intro x
    rw [missingOne,List.mem_filter,decide_eq_true_eq,listed,←h.2]
    constructor
    · rintro ⟨⟨⟨j,rfl⟩,u⟩,t⟩
      exact ⟨j,⟨fun f => t (congrArg w ((waiting_rest i m j).mp f)),u⟩,rfl⟩
    · rintro ⟨j,⟨g,u⟩,rfl⟩
      exact ⟨⟨⟨_,rfl⟩,u⟩,fun e => g ((waiting_rest _ m j).mpr (h.1 _ _ e))⟩
  rw [small_score h.1 (reply_closed _ m) b (forget _ _) _ hz,reply_sites i m]

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem observations : ∀ d : Fin 7, 2≤d.val →
    (atSix (shortList d.val) 2=6 ↔ d.val=5) ∧
    (d.val<5 → d.val+1<atSix (shortList d.val) 2) ∧
    (∀ j : Fin 6, 1≤j.val → j.val≤d.val →
      ∀ t : Fin 7, 2≤t.val → j.val<atSix (missingOne d.val j.val) t.val) := by
  decide +kernel

theorem cutoff (d : Nat) : shortList d=shortList (min d 6) := by
  have h : ∀ x ∈ six, decide (x≤d)=decide (x≤min d 6) := by
    intro x e
    have t : x≤6 := by simp [six] at e; omega
    simp [Nat.le_min,t]
  exact List.filter_congr h

theorem constant (h : Consecutive w d) (e : 2≤d) (g : w i≤5) :
    headValue 2 w i=w i := by
  obtain ⟨a,y⟩ := (h.2 (w i)).mp ⟨i,rfl⟩
  apply (head_eq _ _ _).mpr
  intro q m
  apply Nat.lt_of_not_ge
  intro l
  have v := (after_six h m (show (link 2 w).score q≤6 by omega)).mp rfl
  rw [missingOne,cutoff d] at v
  have x : 2+size (tips i q)≤6 := by
    by_cases b : 2+size (tips i q)≤6
    · exact b
    · rw [atSix,if_neg b] at v
      omega
  have hi : w i<atSix (missingOne (min d 6) (w i)) (2+size (tips i q)) :=
    (observations ⟨min d 6,by omega⟩ (by simp [Nat.le_min,e])).2.2
      ⟨w i,by omega⟩ a (by simp [Nat.le_min,y]; omega)
      ⟨2+size (tips i q),by omega⟩ (by simp)
  unfold missingOne at hi
  omega

theorem six_gone (h : Consecutive w d) (e : 6≤d) (g : w i=6) :
    6<headValue 2 w i := by
  have t : size (tips i (sweep 2 w i))=0 := by
    apply zero.mpr
    rintro v ⟨v,j,rfl⟩
    exact v (.inr (.inr ⟨j,rfl⟩))
  have s : (link 2 w).score (sweep 2 w i)=6 := by
    rw [after_six h (takeAll _ _ _) (by decide : 6≤6),t,g,missingOne,cutoff d,Nat.min_eq_right e]
    decide +kernel
  have j := plus_one (takeAll 2 w i) (by omega)
  omega

end
end StoneValues.Trees
