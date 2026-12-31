import Ranges

/-! Transport the answer at the current row and all successors. -/
namespace Six

set_option maxHeartbeats 2500000

variable {a b c d h A B C D H : Nat}

theorem allowed_iff (r : Same a b c d h A B C D H) {p : Pick} (v : p.valid) :
    allowed a b c d h p ↔ allowed A B C D H p := by
  have h₁ := r.ga
  have h₂ := r.gb
  have h₃ := r.gc
  have h₄ := r.gd
  have h₅ := r.gh
  unfold Pick.valid at v
  unfold allowed
  omega

/-- Factor out the Boolean decision to expose the exact observations it needs. -/
theorem read_rule {s t u v w S T U V W : Nat}
    (pa : s%2 = S%2) (pb : t%2 = T%2) (pc : u%2 = U%2)
    (ph : w%2 = W%2) (zero : w=0 ↔ W=0)
    (q : ∀ p : Nat, p ≤ 3 →
      (2*s+t-v-p)%2 = (2*S+T-V-p)%2 ∧ (2*s+t-v-p)%6 = (2*S+T-V-p)%6)
    (x : (t-(s+v) = 0 ↔ T-(S+V) = 0) ∧ (t-(s+v))%4 = (T-(S+V))%4)
    (z : s+v+2*w ≤ t ↔ S+V+2*W ≤ T) :
    rule s t u v w = rule S T U V W := by
  let p := if S%2 == 1 && T%2 == 0 then 3 else 0
  have qq := q p (by unfold p; split <;> omega)
  have sc : (s+u)%2 = (S+U)%2 := by omega
  have x0 : ((t-(s+v)) == 0) = ((T-(S+V)) == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, x.left]
  have w0 : (w == 0) = (W == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, zero]
  unfold rule
  dsimp only
  rw [pa, pb, pc, ph, sc, x0, w0, x.right, qq.left, qq.right]
  simp only [z,p]

theorem transport (r : Same a b c d h A B C D H) {p : Pick}
    (v : p.valid ∨ p = ⟨0,0,0,0,0⟩)
    (hx : allowed a b c d h p) (hy : allowed A B C D H p) :
    next a b c d h p = next A B C D H p := by
  have limbs : p.i ≤ 1 ∧ p.j ≤ 1 ∧ p.k ≤ 1 ∧ p.l ≤ 1 ∧ p.m ≤ 1 ∧
      (p.i+p.j+p.k+p.l+p.m = 3 ∨ p.i+p.j+p.k+p.l+p.m = 0) := by
    rcases v with t|rfl
    · unfold Pick.valid at t; omega
    · decide
  clear v
  unfold allowed at hx hy
  have pa := r.pa
  have pb := r.pb
  have pc := r.pc
  have ph := r.ph
  have gh := r.gh
  unfold next
  apply read_rule
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro j hj; exact qtest r.sq (by omega) (by omega) (by omega) hj
  · exact xtest r.sx (by omega) (by omega) (by omega)
  · exact ztest r.sz (by omega) (by omega) (by omega)

theorem carry (r : Same a b c d h A B C D H) :
    check a b c d h = check A B C D H := by
  have head : rule a b c d h = rule A B C D H := by
    simpa only [next,Nat.add_zero,Nat.sub_zero] using
      transport r (p:=⟨0,0,0,0,0⟩) (.inr rfl)
        (by simp [allowed]) (by simp [allowed])
  have options : picks.any (win a b c d h) = picks.any (win A B C D H) := by
    have pt : ∀ p ∈ picks, win a b c d h p = win A B C D H p := by
      intro p hp
      have vp := mem_picks.mp hp
      have good := allowed_iff r vp
      by_cases ok : allowed a b c d h p
      · simp only [win, decide_eq_true ok, decide_eq_true (good.mp ok),
          transport r (.inl vp) ok (good.mp ok)]
      · simp only [win, decide_eq_false ok, decide_eq_false (mt good.mpr ok), Bool.false_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun h => by rw [pt p h]
  unfold check
  rw [r.res,head,options]

end Six
