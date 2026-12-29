import Colors

/-! Reduction of arbitrary lengths. There are exactly ten possible
left endpoints in each pair of blocks. -/
namespace BluePins
open StarKayles

def Earlier (n z : Nat) : Prop :=
  ∃ c v, c<n/240 ∧ old (n%12) v ∧ 16*c+v=z

def Here (n z : Nat) : Prop :=
  ∃ v, recent (n%240) v ∧ 16*(n/240)+v=z

theorem within (i : Fin 10) (d : Fin 2) {n c : Nat} (h : c<n/240) :
    K (n-(240*c+pos i+1+d.val)) = K (240+n%12-(pos i+1+d.val)) := by
  have u := (color i).2.1
  apply Fixed.path_eq <;> omega

theorem split_at (n z : Nat) : Cuts blue F n z ↔ Earlier n z ∨ Here n z := by
  constructor
  · rintro ⟨i,t,d,h,hd,a,rfl⟩
    obtain ⟨c,j,rfl⟩ := (blue_iff i).mp h
    let u : Fin 2 := ⟨d-1,by omega⟩
    have e : d=1+u.val := by simp only [u]; omega
    rw [F_pos,translate _ _ _ (K_lt t)]
    by_cases oldBlock : c<n/240
    · left
      refine ⟨c,_,oldBlock,⟨j,u,rfl⟩,?_⟩
      rw [←within j u oldBlock,show n-(240*c+pos j+1+u.val)=t by omega]
    · have f : c=n/240 := by omega
      right
      refine ⟨_,⟨j,u,by omega,rfl⟩,?_⟩
      rw [show n%240-(pos j+1+u.val)=t by omega,f]
  · rintro (⟨c,v,hc,⟨j,d,rfl⟩,rfl⟩|⟨v,⟨j,d,h,rfl⟩,rfl⟩)
    · have u := (color j).2.1
      refine ⟨240*c+pos j,n-(240*c+pos j+1+d.val),1+d.val,
        (blue_iff _).mpr ⟨c,j,rfl⟩,by omega,by omega,?_⟩
      rw [F_pos,translate _ _ _ (K_lt _),within j d hc]
    · refine ⟨240*(n/240)+pos j,n%240-(pos j+1+d.val),1+d.val,
        (blue_iff _).mpr ⟨_,j,rfl⟩,by omega,by omega,?_⟩
      rw [F_pos,translate _ _ _ (K_lt _)]

theorem earlier_lt {n z : Nat} (e : Earlier n z) : z < 16*(n/240) := by
  obtain ⟨c,v,hc,⟨j,d,rfl⟩,rfl⟩ := e
  have v := small (color j).2.2.2 (K_lt (240+n%12-(pos j+1+d.val)))
  omega

theorem here_ge {n z : Nat} (e : Here n z) : 16*(n/240) ≤ z := by
  obtain ⟨v,_,rfl⟩ := e
  omega

end BluePins
