import Reduce
import Scores

/-! Transfer the finite table to an arbitrary tree with distinct
branch sizes, regardless of the number of larger branches. -/
namespace StoneValues.Six
variable {xs : List Nat} {f z : Nat}

theorem bit (xs : List Nat) (z : Nat) : (mark xs).testBit z=true ↔ z∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons a xs ih =>
    rw [mark,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

theorem which (xs : List Nat) (f z : Nat) :
    z∈candidates xs f ↔
    ∃ r d t, (r,d) ∈ splits xs ∧ legal f t d ∧ atSix r (t+d.sum)=z := by
  constructor
  · intro q
    obtain ⟨⟨r,d⟩,h,t⟩ := List.mem_flatMap.mp q
    obtain ⟨v,l,e⟩ := List.mem_map.mp t
    exact ⟨r,d,v,h,List.mem_range.mp l,e⟩
  · rintro ⟨r,d,t,h,u,e⟩
    exact List.mem_flatMap.mpr ⟨(r,d),h,List.mem_map.mpr ⟨t,List.mem_range.mpr u,e⟩⟩

theorem correct (e : xs.Sublist six) (h : f≤6) : Good xs f := by
  obtain ⟨d,b⟩ := subset e
  exact verified (xs,d) b ⟨f,by omega⟩

theorem absent (g : Good xs f) (v : atSix xs f≤6) :
    atSix xs f ∉ candidates xs f := by
  intro t
  have h := g.1 v
  exact Bool.noConfusion (h.symm.trans ((bit _ _).mpr t))

theorem found (g : Good xs f) (cap : z≤6) (e : z<atSix xs f) :
    z∈candidates xs f := (bit _ _).mp (g.2 ⟨_,by omega⟩ e)

end StoneValues.Six
namespace StoneValues.Trees
open Classical Graph Node Six
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p : SetOf (Node l w)} {xs : List Nat}

theorem small_score (u : Unique w) (c : closed p) (h : Brief p xs)
    (e : xs.Sublist six) (z : Nat) (cap : z≤6) :
    (link l w).score p=z ↔ atSix xs (size (loose p))=z := by
  induction eq : left p using Nat.strongRecOn generalizing p xs z with
  | ind n ih =>
    let f := size (loose p)
    have upper : f≤(link l w).score p := close (loose_free c)
    by_cases hf : f≤6
    · have g := correct e hf
      have reach (v : Nat) (hv : v≤6) :
          (link l w).Reach p v ↔ v∈candidates xs f := by
        rw [which]
        constructor
        · rintro ⟨q,m,a⟩
          have k := closes c m
          have := close (loose_free k)
          obtain ⟨r,d,t,b,y,l,x⟩ := project_six u h c m (by omega)
          have sr := (apart h.1 b).1.trans e
          have z' := (ih _ (eq ▸ lowers m) k l sr v hv rfl).mp a
          rw [x] at z'
          exact ⟨r,d,t,b,y,z'⟩
        · rintro ⟨r,d,t,b,y,a⟩
          obtain ⟨q,m,l,x⟩ := select_six u h c b y
          have sr := (apart h.1 b).1.trans e
          have z' := ih _ (eq ▸ lowers m) (closes c m) l sr v hv rfl
          rw [x] at z'
          exact ⟨q,m,z'.mpr a⟩
      change _ ↔ atSix xs f=z
      have above : (link l w).score p≤6 → atSix xs f≤(link l w).score p := by
        intro l
        apply Nat.le_of_not_gt
        intro no
        exact (rule _ _).1 ((reach _ l).mpr (found g l no))
      have below : atSix xs f≤6 → (link l w).score p≤atSix xs f := by
        intro l
        apply Nat.le_of_not_gt
        intro no
        exact absent g l ((reach _ l).mp ((rule _ _).2 _ no))
      omega
    · change _ ↔ atSix xs f=z
      rw [atSix,if_neg hf]
      omega

end
end StoneValues.Trees
