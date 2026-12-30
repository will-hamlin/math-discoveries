import Box
import Shrink

/-! Every triple satisfies the mex identity by descent on its largest pile. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

theorem reduce (ab : a≤b) (bc : b≤c) (large : 26<c) :
    ∃ x y z, x≤y ∧ y≤z ∧ z<c ∧ Near a b c x y z := by
  by_cases h : a+b+4≤c
  · refine ⟨a,b,c-2,ab,by omega,by omega,?_⟩
    have v := long (c:=c-2) ab (by omega)
    rwa [Nat.sub_add_cancel (show 2≤c by omega)] at v
  by_cases j : 6≤a ∧ b+4≤c
  · refine ⟨a-2,b-2,c-4,by omega,by omega,by omega,?_⟩
    have v := last_gap (a:=a-2) (b:=b-2) (c:=c-4) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (show 2≤a by omega),Nat.sub_add_cancel (show 2≤b by omega),
         Nat.sub_add_cancel (show 4≤c by omega)] at v
  by_cases k : 3*a+7≤b+c ∧ a+4≤b
  · refine ⟨a,b-2,c-2,by omega,by omega,by omega,?_⟩
    have v := first_gap (a:=a) (b:=b-2) (c:=c-2) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (show 2≤b by omega),Nat.sub_add_cancel (show 2≤c by omega)] at v
  by_cases m : b+c+12≤3*a
  · refine ⟨a-4,b-4,c-4,by omega,by omega,by omega,?_⟩
    have v := together (a:=a-4) (b:=b-4) (c:=c-4) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (show 4≤a by omega),Nat.sub_add_cancel (show 4≤b by omega),
         Nat.sub_add_cancel (show 4≤c by omega)] at v
  have bound : a+4≤b ∧ c+9≤a+b := by omega
  refine ⟨a-4,b-6,c-6,by omega,by omega,by omega,?_⟩
  have v := inside (a:=a-4) (b:=b-6) (c:=c-6) (by omega) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (show 4≤a by omega),Nat.sub_add_cancel (show 6≤b by omega),
       Nat.sub_add_cancel (show 6≤c by omega)] at v

theorem local_rule (ab : a≤b) (bc : b≤c) : check a b c=true := by
  induction c using Nat.strongRecOn generalizing a b with
  | ind c ih =>
    by_cases l : c≤26
    · exact box ab bc l
    obtain ⟨x,y,z,xy,yz,sm,r⟩ := reduce ab bc (by omega)
    rw [carry ab bc xy yz r]
    exact ih z sm xy yz

end ThreePiles
