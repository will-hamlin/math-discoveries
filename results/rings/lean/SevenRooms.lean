import Core
import Return

/-! Seven rooms with four colors. The first stone is red in room zero.
The only winning replies take one other color there and red in just
one of the two adjacent rooms. -/
namespace Rings.Puzzle
open Rooms Packed
noncomputable section

abbrev Board := State 7 4
abbrev M := Fin 16

def colors (i : M) : Labels 4 := fun j => bit i j
def red : Labels 4 := colors 1
def extra (i : M) : Prop := i=3 ∨ i=5 ∨ i=9
def answer (a : Labels 4) := a=colors 3 ∨ a=colors 5 ∨ a=colors 9

theorem colors_mem (a : Labels 4) : ∃ i, colors i = a := by
  obtain ⟨x,_,e⟩ := exists_view (a,empty)
  refine ⟨⟨x%16,Nat.mod_lt _ (by decide)⟩,?_⟩
  have l := congrArg Prod.fst e
  refine Eq.trans ?_ l
  funext j
  change bit (x%(2^4)) j = bit x j
  rw [bit,bit,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and]

theorem red_iff (j : Fin 4) : red j ↔ j=0 := by
  change bit (2^0) j.val ↔ _
  rw [bit_unit]
  omega

theorem colors_eq (i j : M) : colors i = colors j ↔ i=j := by
  constructor
  · intro e
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k<4
    · exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun e ⟨k,h⟩))
    · exact (below (show i.val<2^4 from i.isLt) (by omega : 4≤k)).trans
        (below (show j.val<2^4 from j.isLt) (by omega)).symm
  · rintro rfl; rfl

theorem color_answer (i : M) : answer (colors i) ↔ extra i := by
  simp only [answer,extra,colors_eq]

theorem red_left (i : M) : view 4 (16*i.val+1) = (red,colors i) := by
  have f : ∀ i : M, ∀ j : Fin 4, bit (16*i.val+1) j ↔ bit 1 j := by decide
  have g : ∀ i : M, ∀ j : Fin 4, bit (16*i.val+1) (4+j.val) ↔ bit i j := by decide
  exact Prod.ext (funext fun j => propext (f i j)) (funext fun j => propext (g i j))

theorem red_right (i : M) : view 4 (16+i.val) = (colors i,red) := by
  have f : ∀ i : M, ∀ j : Fin 4, bit (16+i.val) j ↔ bit i j := by decide
  have g : ∀ i : M, ∀ j : Fin 4, bit (16+i.val) (4+j.val) ↔ bit 1 j := by decide
  exact Prod.ext (funext fun j => propext (f i j)) (funext fun j => propext (g i j))

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem five (a : Labels 4) (h : a 0) :
    (layer 5 (red,a) ↔ answer a) ∧ (layer 5 (a,red) ↔ answer a) := by
  obtain ⟨i,rfl⟩ := colors_mem a
  have tab : ∀ i : M, bit i 0 →
      (bit (atTime 4 5).2 (16*i.val+1) ↔ i=3 ∨ i=5 ∨ i=9) ∧
      (bit (atTime 4 5).2 (16+i.val) ↔ i=3 ∨ i=5 ∨ i=9) := by decide
  have f := (tracking 4 5).2 (16*i.val+1) (by unfold Size; omega)
  have g := (tracking 4 5).2 (16+i.val) (by unfold Size; omega)
  rw [red_left] at f
  rw [red_right] at g
  rw [color_answer]
  exact ⟨f.symm.trans (tab i h).1,g.symm.trans (tab i h).2⟩

theorem four : ¬layer 4 (red,red) := by
  have h := (tracking 4 4).2 17 (by unfold Size; decide)
  rw [show view 4 17 = (red,red) from red_left 1] at h
  exact fun l => (by decide : ¬bit (atTime 4 4).2 17) (h.mpr l)

theorem six (p : Tip 4) : ¬eligible 6 p := by
  intro hp
  obtain ⟨q,l,_⟩ := above hp
  obtain ⟨x,hx,rfl⟩ := exists_view q
  have b := ((tracking 4 6).2 x hx).mpr ((by_max (by decide) 6 _).mpr l)
  rw [show (atTime 4 6).2 = 0 from rfl] at b
  exact zero_b _ b

abbrev z := turn (0 : Fin 7)
abbrev first : Board := start 0 0

theorem forced {t : Board} (g : Grow (ring 7) first t) (i : Nat)
    (hi : 0<i) (hd : i≤6) (ne : t (z i) ≠ empty) : t (z i) = red := by
  have h := ((grow_gap (ring_arc 0) (ring_fits 0 0)).mp g).2 i hi hd
  have l : Below (t (z i)) red := by
    intro j hj
    rcases h j hj with ⟨_,v⟩|⟨_,v⟩
    · exact (red_iff j).mpr v.2
    · exact (red_iff j).mpr v.2
  rw [least_single (i := 0) ne (fun j hj => (red_iff j).mp (l j hj))]
  funext j
  exact propext (red_iff _).symm

def oneSide (t : Board) : Prop :=
  (t (z 1) ≠ empty ∧ t (z 6) = empty) ∨ (t (z 1) = empty ∧ t (z 6) ≠ empty)

theorem smaller (l r : Nat) (c : Cut 6 l r) {t : Board}
    (g : Grow (ring 7) first t) (u : t (z 1) ≠ empty ↔ l=1)
    (v : t (z 6) ≠ empty ↔ r=1) :
    Losing (ring 7) t ↔ Solid (skip z l) (rest 6 l r) t ∧
      layer (rest 6 l r) (t (z l), t (z (6+1-r))) := by
  have a : Arc (ring 7) z 6 := ring_arc 0
  have h : Fits z 6 first := ring_fits 0 0
  rw [solution (by decide) (c.arc a) (c.covered a h g u v),Label,c.tips,
    separate (c.distinct a) (by decide)]

theorem id_z (v : Fin 7) : z v.val = v :=
  (by decide : ∀ w : Fin 7, z w.val = w) v

theorem straight (t : Board) : Solid (skip z 0) 5 t := by
  intro v h x y
  have a : v ≠ 0 := x
  have b : v ≠ 6 := y
  exact (h ⟨v.val,by omega,by omega,by simpa [skip] using id_z v⟩).elim

theorem across (t : Board) : Solid (skip z 1) 5 t := by
  intro v h x y
  have a : v ≠ 1 := x
  have b : v ≠ 0 := y
  have eq : 1+(v.val-1) = v.val := by omega
  exact (h ⟨v.val-1,by omega,by omega,by rw [skip,eq]; exact id_z v⟩).elim

theorem puzzle (t : Board) (g : Grow (ring 7) first t) :
    Losing (ring 7) t ↔ answer (t 0) ∧ oneSide t := by
  have a : Arc (ring 7) z 6 := ring_arc 0
  have h : Fits z 6 first := ring_fits 0 0
  have red0 : t 0 0 := (g 0).1 0 ⟨rfl,rfl⟩
  by_cases x : t (z 1) = empty
  · by_cases y : t (z 6) = empty
    · have k : Fits z 6 t := by
        intro v
        constructor
        · intro e
          exact (h _).mp (below_empty (e ▸ grows g _))
        · rintro ⟨i,hi,hd,rfl⟩
          apply below_empty
          intro j hj
          rcases ((grow_gap a h).mp g).2 i hi hd j hj with ⟨e,_⟩|⟨e,_⟩
          · rw [e,x] at hj; exact hj
          · rw [e,y] at hj; exact hj
      refine iff_of_false (fun l => six _ ((solution (by decide) a k).mp l).2.1.1) ?_
      simp [oneSide,x,y]
    · rw [smaller 0 1 (by constructor <;> decide) g (by simp [x]) (by simp [y])]
      change (Solid (skip z 0) 5 t ∧ layer 5 (t 0, t (z 6))) ↔ _
      rw [forced g 6 (by decide) (by decide) y,(five _ red0).2,and_iff_right (straight _)]
      simp [oneSide,x,y]
  · by_cases y : t (z 6) = empty
    · rw [smaller 1 0 (by constructor <;> decide) g (by simp [x]) (by simp [y])]
      change (Solid (skip z 1) 5 t ∧ layer 5 (t (z 1),t 0)) ↔ _
      rw [forced g 1 (by decide) (by decide) x,(five _ red0).1,and_iff_right (across _)]
      simp [oneSide,x,y]
    · rw [smaller 1 1 (by constructor <;> decide) g (by simp [x]) (by simp [y])]
      change (Solid (skip z 1) 4 t ∧ layer 4 (t (z 1), t (z 6))) ↔ _
      rw [forced g 1 (by decide) (by decide) x,forced g 6 (by decide) (by decide) y]
      simp [four,oneSide,x,y]

#print axioms puzzle
end
end Rings.Puzzle
