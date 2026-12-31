import Tail
namespace Six.Tail

set_option maxHeartbeats 1200000

variable {a b c d h B C D H : Nat}

/-- Four simplifications. The first one only applies deep in the q=0 region. -/
structure Match (a b c d h B C D H : Nat) : Prop where
  legalB : min b 1 = min B 1
  legalC : min c 1 = min C 1
  legalD : min d 1 = min D 1
  legalH : min h 1 = min H 1
  pb : b%2 = B%2
  pc : c%2 = C%2
  r : rem3 a b d h = rem3 a B D H
  gap : (2*a+b ≤ d ∧ 2*a+B ≤ D) ∨
    (b+D = B+d ∧ (b = B ∨ (3 ≤ b ∧ 3 ≤ B ∧ 3 ≤ d ∧ 3 ≤ D)))
  center : c=C ∨ (2 ≤ c ∧ 2 ≤ C)
  top : h=H ∨ (11 ≤ h ∧ 11 ≤ H)

theorem legal (r : Match a b c d h B C D H) {p : Pick} (v : p.valid) :
    allowed a b c d h p ↔ allowed a B C D H p := by
  have e := r.legalB
  have f := r.legalC
  have g := r.legalD
  have j := r.legalH
  unfold Pick.valid at v
  unfold allowed
  omega

theorem label_eq {A : Nat}
    (e : 2*a+b-d = 2*A+B-D) (ae : a=A)
    (p : b%2=B%2) (q : c%2=C%2)
    (f : 2*a+b ≤ d ∨ low (min b d) = low (min B D))
    (g : center c = center C) (t : min ((h+2)/3) 4 = min ((H+2)/3) 4) :
    label a b c d h = label A B C D H := by
  unfold label
  dsimp only
  rw [← e]
  split
  · rw [ae,p,q]
  · rw [f.resolve_left (by omega),ae,g,t]

theorem transport (r : Match a b c d h B C D H) {p : Pick}
    (v : p.valid ∨ p = ⟨0,0,0,0,0⟩)
    (hx : allowed a b c d h p) (hy : allowed a B C D H p) :
    follow a b c d h p = follow a B C D H p := by
  have limbs : p.i ≤ 1 ∧ p.j ≤ 1 ∧ p.k ≤ 1 ∧ p.l ≤ 1 ∧ p.m ≤ 1 ∧
      (p.i+p.j+p.k+p.l+p.m = 3 ∨ p.i+p.j+p.k+p.l+p.m = 0) := by
    rcases v with t|rfl
    · unfold Pick.valid at t; omega
    · decide
  clear v
  unfold allowed at hx hy
  have pb := r.pb
  have pc := r.pc
  unfold follow
  apply label_eq
  · have gap := r.gap
    omega
  · rfl
  · omega
  · omega
  · rcases r.gap with far|⟨eq,hb⟩
    · left; omega
    right
    rcases hb with hb|hb
    · rw [hb,show d=D by omega]
    unfold low
    split <;> split <;> omega
  · have hc := r.center
    unfold center
    split <;> split <;> omega
  · have hh := r.top
    omega

theorem carry (r : Match a b c d h B C D H) :
    ok a b c d h = ok a B C D H := by
  have head : label a b c d h = label a B C D H := by
    simpa only [follow,Nat.add_zero,Nat.sub_zero] using
      transport r (p:=⟨0,0,0,0,0⟩) (.inr rfl)
        (by simp [allowed]) (by simp [allowed])
  have options : picks.any (good a b c d h) = picks.any (good a B C D H) := by
    have pt : ∀ p ∈ picks, good a b c d h p = good a B C D H p := by
      intro p hp
      have vp := mem_picks.mp hp
      have go := legal r vp
      by_cases m : allowed a b c d h p
      · simp only [good, decide_eq_true m, decide_eq_true (go.mp m),
          transport r (.inl vp) m (go.mp m)]
      · simp only [good, decide_eq_false m, decide_eq_false (mt go.mpr m), Bool.false_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun h => by rw [pt p h]
  have eq : 2*a+b-d = 2*a+B-D := by have g := r.gap; omega
  unfold ok
  rw [r.r,head,options,eq]

end Six.Tail
