import SevenRooms

/-! Bijections for the 31 legal moves and the 6 winning replies.
A code records the resulting mask of room zero and the two choices
of entering a neighboring room. -/
namespace Rings.Puzzle
open Rooms Packed
abbrev Code := M × Bool × Bool

def put (x : Code) : Board := fun v j =>
  if v=0 then colors x.1 j else (v=1 ∧ x.2.1 = true ∨ v=6 ∧ x.2.2 = true) ∧ j=0

theorem front (x : Code) : put x 0 = colors x.1 := by funext j; simp [put]
theorem left (x : Code) : put x 1 ≠ empty ↔ x.2.1 = true := by
  rw [present]
  simp [put]
theorem right (x : Code) : put x 6 ≠ empty ↔ x.2.2 = true := by
  rw [present]
  simp [put]

theorem put_inj (x y : Code) (h : put x = put y) : x=y := by
  have e := congrFun h 0
  rw [front,front,colors_eq] at e
  have l := left x
  have r := right x
  rw [h,left] at l
  rw [h,right] at r
  exact Prod.ext e (Prod.ext (Bool.eq_iff_iff.mpr l.symm) (Bool.eq_iff_iff.mpr r.symm))

theorem old : first = put (1,false,false) := by
  funext v i
  by_cases h : v=0
  · subst v
    rw [front]
    change first 0 i = red i
    simp [first,start,red_iff]
  simp [first,start,put,h]

theorem code_grows (x : Code) : Grow (ring 7) first (put x) ↔ bit x.1 0 := by
  constructor
  · intro g
    have := (g 0).1 0 ⟨rfl,rfl⟩
    rw [front] at this
    exact this
  · intro a v
    constructor
    · rintro j ⟨rfl,rfl⟩
      rw [front]; exact a
    · intro j hj hj'
      refine ⟨0,0,⟨rfl,rfl⟩,?_⟩
      by_cases e : v=0
      · exact Or.inl ⟨e,fun g => hj' ⟨e,g⟩⟩
      · simp only [put,if_neg e] at hj
        refine Or.inr ⟨?_,hj.2⟩
        rcases hj.1 with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact ⟨by decide,Or.inr rfl⟩
        · exact ⟨by decide,Or.inl rfl⟩

noncomputable def describe (a : M) (t : Board) : Code := by
  classical
  exact (a,decide (t 1 ≠ empty),decide (t 6 ≠ empty))

theorem all_codes {t : Board} (g : Grow (ring 7) first t) : ∃ x, t = put x := by
  classical
  obtain ⟨i,h⟩ := colors_mem (t 0)
  refine ⟨describe i t,?_⟩
  funext v j
  by_cases e : v=0
  · subst v
    rw [front]
    exact congrFun h.symm j
  have pick (k : Fin 7) (ne : k ≠ 0) :
      t k j ↔ (k=1 ∨ k=6) ∧ t k ≠ empty ∧ j=0 := by
    constructor
    · intro hj
      have u : ¬first k j := fun b => ne b.1
      obtain ⟨w,b,⟨eq,eq'⟩,r⟩ := (g k).2 j hj u
      subst w
      subst b
      rcases r with ⟨x,_⟩|⟨⟨_,x⟩,z⟩
      · exact (ne x).elim
      refine ⟨?_,present.mpr ⟨j,hj⟩,z⟩
      rcases x with x|x
      · exact Or.inr (next_inj (v := k) (w := (6 : Fin 7)) x)
      · exact Or.inl x.symm
    · rintro ⟨r,hj,rfl⟩
      rcases r with rfl|rfl
      · exact (congrFun (forced g 1 (by decide) (by decide) hj) 0).symm ▸
          ((red_iff 0).mpr rfl)
      · exact (congrFun (forced g 6 (by decide) (by decide) hj) 0).symm ▸
          ((red_iff 0).mpr rfl)
  apply propext
  rw [pick _ e]
  simp [put,describe,e]
  grind

def legal (x : Code) := x.1.val.testBit 0 && x != ((1,false,false) : Code)
def succeeds (x : Code) := ([3,5,9] : List M).contains x.1 && x.2.1 != x.2.2

theorem move (x : Code) : Move (ring 7) first (put x) ↔ legal x = true := by
  rw [Move,code_grows]
  have eq : first = put x ↔ x = (1,false,false) := by
    rw [old]
    exact ⟨fun h => (put_inj _ _ h).symm,fun e => by rw [e]⟩
  simp [legal,bit,eq,and_comm]

theorem wins (x : Code) (g : legal x = true) :
    Losing (ring 7) (put x) ↔ succeeds x = true := by
  rw [puzzle _ ((move _).mpr g).2,front,color_answer]
  have a : put x (z 1) = empty ↔ x.2.1 ≠ true := by
    rw [show z 1 = 1 by rfl]; simpa using (not_congr (left x))
  have b : put x (z 6) = empty ↔ x.2.2 ≠ true := by
    rw [show z 6 = 6 by rfl]; simpa using (not_congr (right x))
  rw [oneSide]
  simp only [ne_eq,a,b,succeeds,extra]
  cases x.2.1 <;> cases x.2.2 <;> simp

def possible : List Code :=
  ((List.finRange 16).flatMap fun i =>
    [(i,false,false),(i,false,true),(i,true,false),(i,true,true)]).filter legal

def sixMoves := possible.filter succeeds

theorem possible_iff (x : Code) : x ∈ possible ↔ legal x = true := by
  rcases x with ⟨i,l,r⟩
  cases l <;> cases r <;> simp [possible]

theorem census :
    possible.Nodup ∧ possible.length = 31 ∧ sixMoves.Nodup ∧ sixMoves.length = 6 ∧
    (∀ t, Move (ring 7) first t ↔ ∃ x ∈ possible, t = put x) ∧
    (∀ t, (Move (ring 7) first t ∧ Losing (ring 7) t) ↔ ∃ x ∈ sixMoves, t = put x) ∧
    ∀ x y, put x = put y → x = y := by
  have all (t : Board) : Move (ring 7) first t ↔ ∃ x ∈ possible, t = put x := by
    constructor
    · intro g
      obtain ⟨x,rfl⟩ := all_codes g.2
      exact ⟨x,(possible_iff x).mpr ((move x).mp g),rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (move x).mpr ((possible_iff x).mp h)
  refine ⟨by decide,by decide,by decide,by decide,all,?_,put_inj⟩
  intro t
  rw [all]
  constructor
  · rintro ⟨⟨x,h,rfl⟩,u⟩
    exact ⟨x,List.mem_filter.mpr ⟨h,(wins x ((possible_iff x).mp h)).mp u⟩,rfl⟩
  · rintro ⟨x,h,rfl⟩
    obtain ⟨v,w⟩ := List.mem_filter.mp h
    exact ⟨⟨x,v,rfl⟩,(wins x ((possible_iff x).mp v)).mpr w⟩

#print axioms census
end Rings.Puzzle
