import NearCore
import WideDefs
namespace Seven.Clock
set_option maxHeartbeats 1500000

/-- A move back to an even value at most two below the proposed length. -/
def reply (x y : Board) : Prop :=
  ∃ z, moore y z ∧
    ((wide z ∧ 2*width z+3≤weight x+x.f) ∨
     (special z ∧ weight z+z.f+3≤weight x+x.f) ∨
     (oddShape z ∧ weight z+z.f+4≤weight x+x.f))

theorem two_short {x y : Board} (t : triple x) (m : moore x y) : reply x y := by
  simp only [triple,moore,drops,unit,weight,ordered] at t m
  by_cases b : y.b<x.b ∨ x.f=1
  · refine ⟨⟨0,0,0,x.f,x.f,x.f⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
      simp [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega
  by_cases d : y.d<x.d
  · refine ⟨⟨0,1,1,x.f-1,x.f-1,x.f⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
      simp [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega
  · refine ⟨⟨0,0,0,x.f,x.f,x.f⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
      simp [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega

theorem lone {x y : Board} (t : nugget x) (m : moore x y) : reply x y := by
  unfold nugget at t
  subst x
  simp only [moore,drops,unit,weight,ordered] at m
  by_cases k : y.b=0 ∨ y.f=2
  · refine ⟨⟨0,0,2,2,2,2⟩,?_,.inl ⟨by unfold wide spread; decide,by decide⟩⟩
    simp only [moore,drops,unit,weight,ordered]
    omega
  by_cases j : y.d=1
  · refine ⟨⟨1,1,1,1,2,3⟩,?_,.inr (.inl ⟨by unfold special; decide,by decide⟩)⟩
    simp only [moore,drops,unit,weight,ordered]
    omega
  refine ⟨⟨0,1,1,2,2,3⟩,?_,.inl ⟨by unfold wide spread; decide,by decide⟩⟩
  simp only [moore,drops,unit,weight,ordered]
  omega

end Seven.Clock
