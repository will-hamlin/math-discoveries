import Masks
import Bank

/-! Arithmetic conditions turning the two incidence tables into a full interval of opening values. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {t m k x y : Nat}

structure Fits (t m k x y : Nat) : Prop where
  width : 2≤t
  needs : m+t≤k
  room : 4*x≤m+x
  cover : k<m+x ∨ m+x+t≤k
  wide : x≤y
  reserve : m+x+1≤8*y
  gap : m+2*t≤x+y
  slack : 8*t+y≤4*x

theorem assemble (a : Words 4 t) (z : Words 8 t) (h : Fits t m k x y)
    (u : ∃ c, x=c*t) (v : ∃ r, y=r*t) : Offers m (m+t) k (3*(t+(m+x)+(8*y+1))) := by
  obtain ⟨c,rfl⟩ := u
  obtain ⟨r,rfl⟩ := v
  let b := m+c*t
  let d := if t+b+8*(r*t)=k+1 then 8*(r*t)+1 else 8*(r*t)
  have wide := h.width
  have space := h.room
  have a1 := h.slack
  have f := h.reserve
  have sizeD : 8*(r*t)≤d ∧ d≤8*(r*t)+1 := by unfold d; split <;> omega
  obtain ⟨H,wH,onH,cH⟩ := masks a (b:=b) h.room wide
    (fun i => c*t-i.val) (fun _ => Nat.sub_le _ _)
  obtain ⟨R,wR,onR,cR⟩ := masks z (c:=r) (b:=d) sizeD.1 wide
    (fun _ => r*t) (fun _ => Nat.le_refl _)
  let M : Data t b d := ⟨H,R⟩
  have ht : M.Good m k := by
    refine ⟨by omega,h.needs,by unfold b; omega,h.cover,?_,by unfold b; omega,
      onH,onR,?_,?_,?_,?_,?_⟩
    · unfold d; split <;> omega
    · intro i
      have u := Data.complement (R i)
      have y := wR i
      exact pos.mp (show 0<size (fun a => ¬R i a) by omega)
    · intro i
      change size (H i)+_=b
      rw [wH]; unfold b; omega
    · intro i
      change size (H i)≤size (R i)
      rw [wH,wR]; have := h.wide; omega
    · intro i
      change _<size (H i)+size (R i)
      rw [wH,wR]; have := h.gap; omega
    · intro i j e
      change 2*size (meet (H i) (H j))+size (meet (R i) (R j))≤size (H i)
      rw [wH]
      have := cH i j e
      have := cR i j e
      omega
  exact cheaper (Data.offer ht) (by unfold b; omega)

end
end StoneValues.Linear
