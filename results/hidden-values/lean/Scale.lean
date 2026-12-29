import Triangle

/-! Weighted triangular blocks for simultaneous groups of r bonuses. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {r h f k z n d j : Nat}

def band (r h f : Nat) := slot h (f/r)*r+f%r
def scaled (r h f n : Nat) := if h≤tri (f/r) then n else band r h f

theorem unpack (a : 0<r) (h f : Nat) :
    band r h f/r=slot h (f/r) ∧ band r h f%r=f%r := by
  unfold band
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ a, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt (Nat.mod_lt f a),Nat.mod_mod,Nat.zero_add]
  simp

theorem fits (a : 0<r) (u : tri (f/r)<h) : band r h f<h*r :=
  (Nat.div_lt_iff_lt_mul a).mp (by rw [(unpack a h f).1]; exact small u)

theorem decode_band (a : 0<r) {h' f' : Nat} (l : h'≤h) (d : h≤h'+f'/r)
    (u : tri (f'/r)<h') (e : band r h f=band r h' f') : h=h' ∧ f=f' := by
  have r1 := (unpack a h f).1
  have r2 := (unpack a h f).2
  rw [e,(unpack a h' f').1] at r1
  rw [e,(unpack a h' f').2] at r2
  have q := same_block r1
  rw [←q] at r1
  refine ⟨same_slot u l d r1.symm,?_⟩
  calc
    f = f%r+r*(f/r) := (Nat.mod_add_div f r).symm
    _ = f'%r+r*(f'/r) := by rw [q,r2]
    _ = f' := Nat.mod_add_div _ _

theorem choose_count (a : 0<r) (c : k<h*r) (w : k<scaled r h f n) :
    ∃ j d, d≤h ∧ d*r≤j ∧ j≤f+d*r ∧ (0<d*r ∨ j<f) ∧
      tri (j/r)<h-d ∧ band r (h-d) j=k := by
  have t := (Nat.div_lt_iff_lt_mul a).mpr c
  have rem := Nat.mod_lt k a
  by_cases close : k/r<rating h (f/r) h
  · obtain ⟨j,d,l,b,g,v,u,e⟩ := aim t close
    let z := k%r+j*r
    have zd : z/r=j ∧ z%r=k%r := (Nat.div_mod_unique a).mpr
      ⟨by unfold z; rw [Nat.mul_comm r j],rem⟩
    have high : z≤f+d*r ∧ (0<d*r ∨ z<f) := by
      rcases v with v|v
      · have n1 := (Nat.le_div_iff_mul_le a).mp l
        have n2 := Nat.mul_le_mul_right r v
        rw [Nat.one_mul] at n2
        unfold z; omega
      · have n1 := (Nat.le_div_iff_mul_le a).mp (show j+1≤f/r by omega)
        rw [Nat.succ_mul] at n1
        unfold z; omega
    refine ⟨z,d,g,(Nat.le_div_iff_mul_le a).mp (by rw [zd.1]; assumption),
      high.1,high.2,by rw [zd.1]; assumption,?_⟩
    rw [band,zd.1,zd.2,e,Nat.mul_comm,Nat.div_add_mod]
  · unfold rating at close
    split at close
    · omega
    · next s =>
      rw [scaled,if_neg s] at w
      have div := Nat.div_le_div_right (c:=r) (Nat.le_of_lt w)
      rw [(unpack a h f).1] at div
      have eq : k/r=slot h (f/r) := by omega
      have v : k=slot h (f/r)*r+k%r := by
        rw [←eq,Nat.mul_comm,Nat.div_add_mod]
      unfold band at w
      have e : k%r<f%r := by omega
      let z := k%r+r*(f/r)
      have zz : z/r=f/r ∧ z%r=k%r := (Nat.div_mod_unique a).mpr ⟨rfl,rem⟩
      have l : z<f := by
        have := Nat.mod_add_div f r
        unfold z; omega
      refine ⟨z,0,by omega,by simp,by omega,.inr l,?_,?_⟩
      · rw [zz.1,Nat.sub_zero]; omega
      · rw [band,zz.1,zz.2,Nat.sub_zero]; exact v.symm

end
end StoneValues.HiddenGame
