import Window

/-! One ordinary component, one free Nim heap and one auxiliary heap.
The fixed component has finite depth. Its moves can be arbitrary. -/
namespace Many
open Auxiliary

structure Arena (α : Type) where
  depth : α → Nat
  turn : α → α → Prop
  down : ∀ {x y}, turn x y → depth y < depth x
  longest : ∀ x, 0 < depth x → ∃ y, turn x y ∧ depth y + 1 = depth x

variable {α : Type} (R : Arena α)

inductive Move (a : Nat) (x : α) (c : Nat) : Nat → α → Nat → Prop
  | first {i} : i < a → Move a x c i x c
  | game {i y} : i ≤ a → R.turn x y → Move a x c i y c
  | last {i t} : i ≤ a → t < c → Move a x c i x t

variable {R} {a i c t : Nat} {x y : α}

theorem Move.down (m : Move R a x c i y t) :
    i + R.depth y + t < a + R.depth x + c := by
  cases m with
  | first u => omega
  | game u v => have := R.down v; omega
  | last u v => omega

variable (R)

noncomputable def F (a : Nat) (x : α) (c : Nat) : Nat :=
  mex fun v => ∃ i y t, ∃ _m : Move R a x c i y t, F i y t = v
termination_by a + R.depth x + c
decreasing_by exact _m.down

def Has (a : Nat) (x : α) (c v : Nat) : Prop :=
  ∃ i y t, ∃ _m : Move R a x c i y t, F R i y t = v

theorem rules (a : Nat) (x : α) (c : Nat) :
    Mex (Has R a x c) (F R a x c) ∧ F R a x c ≤ a + R.depth x + c := by
  induction eq : a + R.depth x + c using Nat.strongRecOn generalizing a x c with
  | ind n ih =>
    have no : ¬ Has R a x c n := by
      rintro ⟨i,y,k,m,p⟩
      have l := m.down
      have := (ih (i+R.depth y+k) (by omega) i y k rfl).2
      omega
    have e : F R a x c = mex (Has R a x c) := by rw [F]; rfl
    have s : Mex (Has R a x c) (F R a x c) := e.symm ▸ mex_spec no
    exact ⟨s,Nat.le_of_not_gt (fun h => no (s.2 n h))⟩

theorem ceiling (a : Nat) (x : α) (c : Nat) :
    F R a x c ≤ a + R.depth x + c := (rules R a x c).2

variable {R}

theorem miss (m : Move R a x c i y t) : F R i y t ≠ F R a x c :=
  fun e => (rules _ _ _ _).1.1 ⟨i,y,t,m,e⟩

theorem found {v : Nat} (h : v < F R a x c) : Has R a x c v :=
  (rules _ _ _ _).1.2 v h

theorem strict (h : i < a) (x : α) (c : Nat) : F R i x c < F R a x c := by
  have ne := miss (R:=R) (x:=x) (c:=c) (.first h)
  by_cases t : F R a x c < F R i x c
  · obtain ⟨j,y,k,m,e⟩ := found t
    apply False.elim
    refine miss (R:=R) (a:=a) (x:=x) (c:=c) ?_ e
    cases m with
    | first _ => exact .first (by omega)
    | game _ v => exact .game (by omega) v
    | last _ v => exact .last (by omega) v
  · omega

theorem step (h : i ≤ a) (x : α) (c : Nat) :
    F R i x c + (a-i) ≤ F R a x c := by
  induction a with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ a ih =>
    by_cases u : i ≤ a
    · have grow : F R a x c < F R (a+1) x c := strict (R:=R) (Nat.lt_succ_self a) x c
      have := ih u
      omega
    · have e : i=a+1 := by omega
      simp [e]

variable (R)

noncomputable def g (x : α) := F R 0 x 0

theorem small (x : α) : g R x ≤ R.depth x := by
  simpa [g] using ceiling R 0 x 0

theorem nim (x : α) (c : Nat) : F R 0 x c = g R x ^^^ c := by
  induction eq : R.depth x+c using Nat.strongRecOn generalizing x c with
  | ind n ih =>
    by_cases u : g R x ^^^ c < F R 0 x c
    · obtain ⟨i,y,t,m,e⟩ := found u
      cases m with
      | first h => omega
      | game h v =>
        have := R.down v
        rw [Nat.eq_zero_of_le_zero h,ih _ (by omega) y c rfl] at e
        have z := congrArg (· ^^^ c) e
        simp only [undo] at z
        exact False.elim (miss (R:=R) (a:=0) (c:=0) (.game (Nat.le_refl _) v) z)
      | last h v =>
        rw [Nat.eq_zero_of_le_zero h,ih _ (by omega) x t rfl,Nat.xor_comm,Nat.xor_comm (g R x)] at e
        have z := congrArg (· ^^^ g R x) e
        simp only [undo] at z
        omega
    · by_cases w : F R 0 x c < g R x ^^^ c
      · rcases lower w with p|p
        · obtain ⟨i,y,t,m,e⟩ := found (show F R 0 x c ^^^ c < F R 0 x 0 from p)
          cases m with
          | first h => omega
          | last _ h => omega
          | game h v =>
            have := R.down v
            rw [Nat.eq_zero_of_le_zero h] at e
            have z := ih _ (by omega) y c rfl
            rw [show g R y = F R 0 x c ^^^ c from e,undo] at z
            exact False.elim (miss (R:=R) (a:=0) (.game (Nat.le_refl _) v) z)
        · have z := ih _ (by omega) x (F R 0 x c ^^^ g R x) rfl
          rw [Nat.xor_comm (g R x),undo] at z
          exact False.elim (miss (R:=R) (a:=0) (c:=c) (.last (Nat.le_refl _) p) z)
      · omega

theorem aligned {k M B : Nat} (pow : M=2^k) (d : M ∣ B)
    (h : R.depth x < M) (lo : B ≤ c) (a : Nat) : B+a ≤ F R a x c := by
  have z := step (R:=R) (Nat.zero_le a) x c
  rw [nim] at z
  have := stays pow d (Nat.lt_of_le_of_lt (small R x) h) lo
  omega

/-- The c old values from row zero use up c places below c+a.
All of the first a+1 entries in the current column avoid them. -/
theorem reserve (h : R.depth x ≤ a) (c : Nat) : c+a ≤ F R a x c := by
  by_cases bad : F R a x c < c+a
  · let f := fun i => if i < c then F R 0 x i else F R (i-c) x c
    have ord {i j : Nat} (u : i<j) : f i ≠ f j := by
      unfold f
      split <;> split
      · exact miss (.last (Nat.le_refl _) u)
      · exact miss (.last (Nat.zero_le _) (by omega))
      · omega
      · exact Nat.ne_of_lt (strict (by omega) x c)
    have inj : ∀ i j, f i = f j → i=j := by
      intro i j e
      have l : ¬ i<j := fun p => ord p e
      have r : ¬ j<i := fun p => ord p e.symm
      omega
    have fit (i) (l : i ≤ c+a) : 0 ≤ f i ∧ f i < c+a := by
      refine ⟨Nat.zero_le _,?_⟩
      unfold f
      split
      · have := ceiling R 0 x i
        omega
      · have := step (R:=R) (i:=i-c) (a:=a) (by omega) x c
        omega
    have := slots f inj fit
    omega
  · omega

end Many
