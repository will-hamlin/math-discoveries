import Probes
import Obstruction

namespace Six

set_option maxHeartbeats 1400000

theorem invariant (a b c d h v w : Nat) :
    rule a (b+2*v) (c+2*w) (d+2*v) h = rule a b c d h := by
  have q : 2*a+(b+2*v)-(d+2*v) = 2*a+b-d := by omega
  have x : b+2*v-(a+(d+2*v)) = b-(a+d) := by omega
  have z : (a+(d+2*v)+2*h ≤ b+2*v) ↔ a+d+2*h ≤ b := by omega
  have p : (b+2*v)%2 = b%2 := by omega
  have t : (c+2*w)%2 = c%2 := by omega
  have u : (a+(c+2*w))%2 = (a+c)%2 := by omega
  simp only [rule, q,x,z,p,t,u]

theorem slices : SliceClassification := by
  intro j sj y sy
  constructor
  · intro hy
    have ty := hy.1
    have p := gap_action sj y sy hy
    unfold sorted at sy
    unfold total at ty
    have need := classification sj p (by unfold rem3; omega)
    refine ⟨y.w,(y.b-y.a)/2,(y.c-y.b)/2,?_⟩
    cases y
    simp only [Board.mk.injEq] at *
    repeat' first | constructor | rfl | omega
  · rintro ⟨r,v,w,rfl⟩
    constructor
    · simp only [total]; omega
    intro x sx tx
    have so : sorted (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w⟩) := by
      simp only [sorted,add] at *
      omega
    have rs : total (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w⟩) % 3 ≠ 2 := by
      simp only [total,add] at *
      omega
    rw [winner _ sx (by omega),winner _ so rs]
    have eq : forecast (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w⟩) = forecast x := by
      unfold forecast
      rw [← invariant (x.a-x.w) (x.b-x.a) (x.c-x.b) (x.d-x.c) (x.e-x.d) v w]
      unfold sorted at sx
      simp only [add]
      congr 1 <;> omega
    rw [eq]

theorem triple (y : Board) (sy : sorted y) (hy : universal y) :
    universal (add (add y y) y) := by
  intro x sx
  have h₁ : sorted (add x y) := by simp only [sorted,add] at *; omega
  have h₂ : sorted (add (add x y) y) := by simp only [sorted,add] at *; omega
  have e : add x (add (add y y) y) = add (add (add x y) y) y := by
    simp only [add,Board.mk.injEq]; omega
  rw [e]
  exact (hy _ sx).trans ((hy _ h₁).trans (hy _ h₂))

theorem all_positions : GlobalClassification := by
  intro y sy
  constructor
  · intro hy
    have h := triple y sy hy
    have st : sorted (add (add y y) y) := by simp only [sorted,add] at *; omega
    obtain ⟨r,v,w,eq⟩ := (slices 0 (by decide) _ st).mp
      ⟨by simp only [total,add]; omega, fun x hx _ => h x hx⟩
    have e := h (board 7 0 0 0 3) (by unfold sorted board; decide)
    rw [eq] at e
    have win := e.mp ((obstruction 0 0).mpr ⟨rfl,rfl⟩)
    have b : add (board 7 0 0 0 3) ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w⟩ =
        raised r (board 7 (2*v) (2*w) (2*v) 3) := by
      simp only [add,board,raised,Board.mk.injEq]
      omega
    rw [b,raise_all,obstruction] at win
    refine ⟨y.w,?_⟩
    cases y
    simp only [add,Board.mk.injEq] at eq ⊢
    repeat' first | constructor | rfl | omega
  · rintro ⟨r,rfl⟩ x _
    have e : add x ⟨r,r,r,r,r,r⟩ = raised r x := by
      simp only [add,raised,Board.mk.injEq]
      omega
    rw [e,raise_all]

end Six
