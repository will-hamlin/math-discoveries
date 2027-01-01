import Bridge

/-! Finite strategy certificates. With zero extra ones we have exact move
    lists even at the edge of the board, including terminal positions. -/
namespace Five
open Longest Longest.Move Longest.Rules

def Holds (k : Nat) (side : Int → Prop) (s : Int) (a : Row) : Prop :=
  (game k).Team side (plus 0 a) s

variable {a b : Row} {k n : Nat} {m : Move} {s : Int} {side : Int → Prop}

theorem finish (last : side (s-1)) (ha : a.length ≤ 7) (stop : options k a = []) :
    Holds k side s a := by
  apply Team.done _ last
  intro m e
  have := exhaustive ha (.inr rfl) e
  simp [stop] at this

theorem take (m : Move) (b : Row) (me : side s) (e : edge k a m b = true)
    (w : Holds k side (s+1) b) : Holds k side s a := by
  have e' := (Bool.and_eq_true _ _).mp e
  apply Team.take me m (avail ((Bool.and_eq_true _ _).mp e'.1).2)
  rw [sameStep 0 e]
  exact w

inductive AllWin (k : Nat) (side : Int → Prop) (s : Int) (a : Row) : List Move → Prop
  | nil : AllWin k side s a []
  | cons (m : Move) (b : Row) {ms : List Move} (e : edge k a m b = true)
      (yes : Holds k side (s+1) b) (rest : AllWin k side s a ms) :
      AllWin k side s a (m :: ms)

theorem AllWin.live {ms : List Move} (ok : AllWin k side s a ms) (nonempty : ms ≠ []) :
    ∃ m, (game k).Enabled (plus 0 a) m := by
  cases ok with
  | nil => contradiction
  | cons r b e yes rest =>
    have h := (Bool.and_eq_true _ _).mp e
    exact ⟨r, avail ((Bool.and_eq_true _ _).mp h.1).2⟩

theorem AllWin.child {ms : List Move} (ok : AllWin k side s a ms) (el : m ∈ ms) :
    (game k).Team side ((game k).step (plus 0 a) m) (s+1) := by
  induction ok with
  | nil => simp at el
  | cons r b e yes rest ih =>
    rcases List.mem_cons.mp el with h | h
    · subst r
      rw [sameStep 0 e]
      exact yes
    · exact ih h

theorem wait (ms : List Move) (other : ¬side s)
    (ha : a.length ≤ 7) (es : options k a = ms) (live : ms ≠ [])
    (ok : AllWin k side s a ms) : Holds k side s a := by
  apply Team.wait other (ok.live live)
  intro m e
  apply ok.child
  rw [←es]
  exact exhaustive ha (.inr rfl) e

theorem toStart (h : Holds k side 0 [n]) : (game k).Team side (start n) 0 := by
  have eq : plus 0 [n] = start n := by
    funext u
    cases u <;> simp [plus, base, start, dot]
  unfold Holds at h
  rwa [eq] at h

theorem exclusive {r : Rules} {x : Board} (p : r.Team side x s)
    (q : r.Team (fun t => ¬side t) x s) : False := by
  induction p with
  | done none won =>
    cases q with
    | done _ last => exact last won
    | take _ m e => exact none m e
    | wait _ live => obtain ⟨m,e⟩ := live; exact none m e
  | take me m e _ ih =>
    exact ih (q.opponent (fun h => h me) e rfl)
  | wait other live _ ih =>
    cases q with
    | done none => obtain ⟨m,e⟩ := live; exact none m e
    | take _ m e w => exact ih m e w
    | wait no => exact no other

end Five
