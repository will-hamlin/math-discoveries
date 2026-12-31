import Std

/-! Auxiliary Nim on three heaps. Throughout, the first heap is the
auxiliary heap. We derive all properties from the move relation.
The elementary xor argument is shared with the Star Kayles proofs. -/
namespace Auxiliary

/-- Reduce either ordinary heap with optional reduction of the first
heap, or reduce the first heap on its own. -/
def Move (a b c i j k : Nat) : Prop :=
  i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ (j = b ∨ k = c) ∧ i+j+k < a+b+c

def Mex (P : Nat → Prop) (v : Nat) : Prop := (¬ P v) ∧ ∀ t, t < v → P t

open scoped Classical in
noncomputable def mex (P : Nat → Prop) : Nat :=
  if h : ∃ v, Mex P v then h.choose else 0

theorem mex_spec {P : Nat → Prop} {u : Nat} (h : ¬ P u) : Mex P (mex P) := by
  have ex {z : Nat} (miss : ¬ P z) : ∃ v, Mex P v := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases all : ∀ t, t < z → P t
      · exact ⟨z,miss,all⟩
      · exact Classical.byContradiction fun e =>
          all fun i k => Classical.byContradiction fun no => e (ih i k no)
  rw [mex,dif_pos (ex h)]
  exact Classical.choose_spec _

noncomputable def G (a b c : Nat) : Nat :=
  mex fun v => ∃ i j k, ∃ _m : Move a b c i j k, G i j k = v
termination_by a+b+c
decreasing_by exact _m.2.2.2.2

def Has (a b c v : Nat) : Prop := ∃ i j k, ∃ _m : Move a b c i j k, G i j k = v

theorem spec (a b c : Nat) : Mex (Has a b c) (G a b c) ∧ G a b c ≤ a+b+c := by
  induction eq : a+b+c using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
    have no : ¬ Has a b c n := by
      rintro ⟨i,j,k,m,p⟩
      have lt := m.2.2.2.2
      have sm := (ih (i+j+k) (by omega) i j k rfl).2
      omega
    have e : G a b c = mex (Has a b c) := by rw [G]; rfl
    have s : Mex (Has a b c) (G a b c) := e.symm ▸ mex_spec no
    exact ⟨s,Nat.le_of_not_gt (fun h => no (s.2 n h))⟩

variable {a b c i j k : Nat}

theorem top (a b c : Nat) : G a b c ≤ a+b+c := (spec a b c).2

theorem missed (m : Move a b c i j k) : G i j k ≠ G a b c :=
  fun e => (spec a b c).1.1 ⟨i,j,k,m,e⟩

theorem hit {v : Nat} (h : v < G a b c) : Has a b c v := (spec a b c).1.2 v h

theorem strict (h : i < a) (b c : Nat) : G i b c < G a b c := by
  have ne := missed (show Move a b c i b c by unfold Move; omega)
  by_cases t : G a b c < G i b c
  · obtain ⟨x,y,z,m,e⟩ := hit t
    exact False.elim (missed (show Move a b c x y z by unfold Move at *; omega) e)
  · omega

theorem step (h : i ≤ a) (b c : Nat) : G i b c + (a-i) ≤ G a b c := by
  induction a with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ a ih =>
    by_cases u : i ≤ a
    · have grow : G a b c < G (a+1) b c := strict (Nat.lt_succ_self a) b c
      have := ih u
      omega
    · have e : i=a+1 := by omega
      simp [e]

theorem full_persists (h : i ≤ a) (e : G i b c = i+b+c) : G a b c = a+b+c := by
  have := step h b c
  have := top a b c
  omega

theorem lower {x y z : Nat} (h : z < x ^^^ y) :
    z ^^^ y < x ∨ z ^^^ x < y := by
  have dx : (z ^^^ y)/2 = z/2 ^^^ y/2 := Nat.xor_div_two
  have dy : (z ^^^ x)/2 = z/2 ^^^ x/2 := Nat.xor_div_two
  have dz : (x ^^^ y)/2 = x/2 ^^^ y/2 := Nat.xor_div_two
  by_cases u : z/2 < x/2 ^^^ y/2
  · have r := lower u
    omega
  · have e : z/2 = x/2 ^^^ y/2 := by omega
    have a : (z ^^^ y)/2 = x/2 := by rw [dx,e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have b : (z ^^^ x)/2 = y/2 := by
      rw [dy,e,Nat.xor_comm (x/2),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have s : (x ^^^ y)%2 = 1 := by omega
    have m := Nat.xor_mod_two_eq_one.mp s
    have v := @Nat.xor_mod_two_eq_one z y
    have w := @Nat.xor_mod_two_eq_one z x
    omega
termination_by x+y
decreasing_by
  have r : x≠0 ∨ y≠0 := by
    by_cases t : x=0
    · right
      intro e
      simp [t,e] at h
    · exact .inl t
  omega

theorem undo (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem plain (b c : Nat) : G 0 b c = b ^^^ c := by
  induction eq : b+c using Nat.strongRecOn generalizing b c with
  | ind n ih =>
    by_cases u : b ^^^ c < G 0 b c
    · obtain ⟨i,j,k,m,e⟩ := hit u
      unfold Move at m
      have t : i=0 := by omega
      subst i
      rw [ih (j+k) (by omega) j k rfl] at e
      rcases m.2.2.2.1 with p|p
      · subst j
        rw [Nat.xor_comm b k,Nat.xor_comm b c] at e
        have v := congrArg (· ^^^ b) e
        simp only [undo] at v
        omega
      · subst k
        have v := congrArg (· ^^^ c) e
        simp only [undo] at v
        omega
    · by_cases w : G 0 b c < b ^^^ c
      · rcases lower w with t|t
        · let j := G 0 b c ^^^ c
          have h : j<b := t
          have z := ih (j+c) (by omega) j c rfl
          rw [show j ^^^ c = G 0 b c from undo _ _] at z
          exact False.elim (missed (show Move 0 b c 0 j c by unfold Move; omega) z)
        · let k := G 0 b c ^^^ b
          have h : k<c := t
          have z := ih (b+k) (by omega) b k rfl
          rw [Nat.xor_comm,show k ^^^ b = G 0 b c from undo _ _] at z
          exact False.elim (missed (show Move 0 b c 0 b k by unfold Move; omega) z)
      · omega

theorem base (a b c : Nat) : (b ^^^ c) + a ≤ G a b c := by
  simpa only [plain,Nat.sub_zero] using step (Nat.zero_le a) b c

theorem side (a c : Nat) : G a 0 c = a+c := by
  have h := base a 0 c
  rw [Nat.zero_xor] at h
  have := top a 0 c
  omega

/-- For fixed auxiliary pile and last pile, weak lower bounds on an
initial segment of the row force all the sharp upper bounds there. -/
theorem fill (h : ∀ j, j ≤ b → c ≤ G a j c) : G a b c = a+b+c := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have hi := top a b c
    have lo := h b (by omega)
    by_cases z : b=0
    · simp [z,side]
    by_cases u : G a b c < a+c
    · let i := G a b c - c
      have lt : i<a := by unfold i; omega
      have e : G i 0 c = G a b c := by rw [side]; unfold i; omega
      exact False.elim (missed (show Move a b c i 0 c by unfold Move; omega) e)
    by_cases v : G a b c < a+b+c
    · let j := G a b c - (a+c)
      have lt : j < b := by unfold j; omega
      have e : G a j c = G a b c := by
        rw [ih j lt (fun q t => h q (by omega))]
        unfold j
        omega
      exact False.elim (missed (show Move a b c a j c by unfold Move; omega) e)
    omega

end Auxiliary
