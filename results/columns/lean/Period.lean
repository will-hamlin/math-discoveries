import Openings

/-! A single equality of opening frontiers proves periodicity forever. -/
namespace Chain

theorem iterate_starts (a : Machine) (m n d : Nat) (he : starts a m = starts a n) :
    starts a (m+d) = starts a (n+d) := by
  induction d with
  | zero => exact he
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,starts,starts,ih]

theorem classify {a : Machine} (k : Kernel a.g (a.yes 0))
    {c p : Nat} (pos : 0 < p) (h : starts a (c+p) = starts a c)
    (rule : Nat → Prop)
    (periodic : ∀ n, c ≤ n → (rule (n+p) ↔ rule n))
    (small : ∀ n : Fin (c+p), existsStart a n = true ↔ rule n)
    (n : Nat) : First a.g n ↔ rule n := by
  rw [first_iff k n]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < c+p
    · exact small ⟨n,hn⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    have he := iterate_starts a _ _ d h
    have pe := periodic (c+d) (by omega)
    rw [show c+d+p = c+p+d by omega] at pe
    rw [pe,← ih (c+d) (by omega),existsStart,existsStart,he]

/-- This identifies an opening by reducing the numbers of blank
columns on either side to two bounded counters. -/
def clip (c p x : Nat) := if x < c then x else c + (x-c) % p

theorem clip_lt (c x : Nat) {p : Nat} (hp : 0 < p) : clip c p x < c+p := by
  have := Nat.mod_lt (x-c) hp
  unfold clip
  split <;> omega

theorem drift_clip {a : Machine} {i c p : Nat} (hp : 0 < p)
    (h : drift a i (c+p) = drift a i c) (x : Nat) :
    drift a i x = drift a i (clip c p x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x < c
    · rw [clip,if_pos hx]
    by_cases hy : x < c+p
    · rw [clip,if_neg hx,Nat.mod_eq_of_lt (show x-c < p by omega),Nat.add_sub_cancel' (by omega)]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hy)
    rw [drift_add a i (c+p),h,← drift_add,ih (c+d) (by omega)]
    rw [clip,clip,if_neg (show ¬c+d<c by omega),if_neg hx,
      show c+p+d-c = p+d by omega,Nat.add_mod_left,Nat.add_sub_cancel_left]

theorem opening_clip {a : Machine} (k : Kernel a.g (a.yes 0))
    {c p : Nat} (hp : 0 < p) (h : drift a 0 (c+p) = drift a 0 c)
    (tail : ∀ x : Fin (c+p), ∀ r : Fin a.g.length,
      let i := a.go (drift a 0 x) (2^r.val)
      drift a i (c+p) = drift a i c)
    (x r y : Nat) (hr : r < a.g.length) :
    Losing a.g (single x r y) ↔
      a.fin (a.read 0 (single (clip c p x) r (clip c p y))) = true := by
  rw [k.correct (single_along x r y hr),Machine.yes,read_single,read_single,drift_clip hp h x]
  have ht : drift a (a.go (drift a 0 (clip c p x)) (2^r)) (c+p) =
      drift a (a.go (drift a 0 (clip c p x)) (2^r)) c :=
    tail ⟨_,clip_lt c x hp⟩ ⟨r,hr⟩
  rw [drift_clip hp ht y]

end Chain
