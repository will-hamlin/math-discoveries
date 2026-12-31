import Far
import Classification

namespace Six

set_option maxHeartbeats 1200000

def trial (a b c v w t : Nat) : Bool :=
  if rem3 a (b+v) v t = 2 then Tail.label a (b+v) (c+w) v t
  else rule a (b+v) (c+w) v t

theorem trial_ok {a b c v w t : Nat} (ha : a ≤ 2) (hb : b ≤ 5) :
    losing (board a (b+v) (c+w) v t) ↔ trial a b c v w t = true := by
  unfold trial
  split
  · apply Tail.formula <;> omega
  · apply formula; assumption

def few (v : Nat) := if v = 0 then 0 else 2
def cap (t : Nat) := if t < 10 then t else 10+(t-10)%3

theorem shrink_trial (a b c v w t : Nat) (hb : b ≤ 5)
    (hv : v%2=0) (hw : w%2=0) :
    trial a b c v w t = trial a b c (few v) (few w) (cap t) := by
  have red (v w t : Nat) (ev : v%2=0) (ew : w%2=0) :
      rule a (b+v) (c+w) v t = rule a b c 0 t := by
    simpa only [show 2*(v/2)=v by omega, show 2*(w/2)=w by omega,Nat.zero_add]
      using invariant a b c 0 t (v/2) (w/2)
  have rr : rule a b c 0 t = rule a b c 0 (cap t) := by
    by_cases top : t < 10
    · simp [cap,top]
    rw [far_eq (by omega),far_eq (by unfold cap; split <;> omega)]
  have r : rem3 a (b+v) v t = rem3 a (b+few v) (few v) (cap t) := by
    unfold rem3 cap
    split <;> omega
  unfold trial
  rw [r]
  split
  · have low : Tail.low v = Tail.low (few v) := by
      unfold Tail.low few
      split <;> split <;> split <;> omega
    have eqC : Tail.center (c+w) = Tail.center (c+few w) := by
      unfold Tail.center few
      split <;> split <;> split <;> omega
    have ht : min ((t+2)/3) 4 = min ((cap t+2)/3) 4 := by
      unfold cap; split <;> omega
    have ev : (b+v)%2=(b+few v)%2 := by unfold few; split <;> omega
    have ew : (c+w)%2=(c+few w)%2 := by unfold few; split <;> omega
    simp only [Tail.label,show 2*a+(b+v)-v=2*a+b by omega,
      show 2*a+(b+few v)-few v=2*a+b by omega,
      show min (b+v) v=v by omega,show min (b+few v) (few v)=few v by omega,
      low,eqC,ht,ev,ew]
  · rw [red v w t hv hw, red (few v) (few w) (cap t)
        (by unfold few; split <;> decide) (by unfold few; split <;> decide),rr]

def once (a b c v w t : Nat) := trial a b c 0 0 0 == trial a b c v w t

theorem four_tests :
    ∀ i k : Fin 2, ∀ h : Fin 13,
      let v := 2*i.val
      let w := 2*k.val
      let t := h.val
      (once 1 1 0 v w t = true → t=0) ∧
      (once 2 0 0 v w t = true → once 1 5 0 v w t = true → t=0 ∨ t=2) ∧
      (once 1 0 1 v w t = true → t=0) := by decide +kernel

theorem last_gap {j v w t : Nat} (sj : j≤2) (ev : v%2=0) (ew : w%2=0)
    (g : ∀ a b c : Nat, rem3 a b 0 0 = j →
      (losing (board a b c 0 0) ↔ losing (board a (b+v) (c+w) v t))) :
    t=0 ∨ (j=1 ∧ t=2) := by
  have test {a b c : Nat} (ha : a≤2) (hb : b≤5) (cls : rem3 a b 0 0=j) :
      once a b c (few v) (few w) (cap t) = true := by
    have e := g a b c cls
    have e₀ := trial_ok (c:=c) (v:=0) (w:=0) (t:=0) ha hb
    simp only [Nat.add_zero] at e₀
    rw [e₀,trial_ok ha hb,shrink_trial a b c v w t hb ev ew] at e
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr e)
  let i : Fin 2 := ⟨few v/2,by unfold few; split <;> decide⟩
  let k : Fin 2 := ⟨few w/2,by unfold few; split <;> decide⟩
  have info := four_tests i k ⟨cap t,by unfold cap; split <;> omega⟩
  dsimp only at info
  have ie : 2*i.val=few v := by unfold i; dsimp only; unfold few; split <;> decide
  have ke : 2*k.val=few w := by unfold k; dsimp only; unfold few; split <;> decide
  rw [ie,ke] at info
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · have e := info.1 (test (by decide) (by decide) (by decide))
    unfold cap at e; split at e <;> omega
  · have e := info.2.1 (test (by decide) (by decide) (by decide))
        (test (by decide) (by decide) (by decide))
    unfold cap at e; split at e <;> omega
  · have e := info.2.2 (test (by decide) (by decide) (by decide))
    unfold cap at e; split at e <;> omega

end Six
