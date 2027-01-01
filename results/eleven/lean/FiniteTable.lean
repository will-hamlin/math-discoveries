import Opening

/-! A finite verifier for three-row Chomp tables. The inputs are data.
Even the finite checks below are reduced by Lean's kernel. -/

namespace Chomp.Gate

abbrev Grid := Nat → Nat → Nat

def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allLt p n && p n

theorem allLt_iff (p : Nat → Bool) (n : Nat) :
    allLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · intro h i hi
      by_cases e : i = n
      · exact e.symm ▸ h.2
      exact h.1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

def mask (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mask v n ||| 2^(v n)

theorem mask_iff {v : Nat → Nat} {n i : Nat} :
    (mask v n).testBit i = true ↔ ∃ t < n, v t = i := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (⟨t,ht,h⟩ | h)
      · exact ⟨t,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨t,l,h⟩
      by_cases e : t = n
      · exact .inr (e ▸ h)
      exact .inl ⟨t,by omega,h⟩

def forbidden (g : Grid) (q r : Nat) :=
  mask (fun t => g t (min r t)) q ||| mask (g q) r

theorem forb_iff {g : Grid} {q r p : Nat} :
    (forbidden g q r).testBit p = true ↔
      (∃ t < q, g t (min r t) = p) ∨ (∃ s < r, g q s = p) := by
  simp only [forbidden,Nat.testBit_or,Bool.or_eq_true,mask_iff]

def filled (x p : Nat) : Bool := (x &&& (2^p - 1)) == (2^p - 1)

theorem lower_filled {x p v : Nat} (h : filled x p = true) (lt : v < p) :
    x.testBit v = true := by
  have a : x &&& (2^p - 1) = 2^p - 1 := beq_iff_eq.mp h
  have b := congrArg (fun n : Nat => n.testBit v) a
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lt,
    Bool.and_true] using b

def validCell (g : Grid) (q r : Nat) : Bool :=
  let p := g q r
  if p < q then decide (r < p) && (g p r == p)
  else
    let x := forbidden g q r
    decide (r < p) && (decide (r = q) || decide (q ≤ g (q-1) r)) &&
      !(x.testBit p) && filled (x ||| (2^(max q 1) - 1)) p

def valid (g : Grid) (n : Nat) : Bool :=
  allLt (fun q => allLt (validCell g q) (q+1)) n

variable {q r p n : Nat} {g : Grid}

theorem unseen (hr : r ≤ q) (hq : q ≤ f q r) :
    (forbidden f q r).testBit (f q r) ≠ true := by
  intro h
  rcases forb_iff.mp h with ⟨t,lt,e⟩ | ⟨s,lt,e⟩
  · by_cases a : t ≤ r
    · rw [Nat.min_eq_right a] at e
      exact no_earlier_diagonal hr rfl a lt e
    rw [Nat.min_eq_left (by omega : r ≤ t)] at e
    exact row_distinct (by omega) lt hq rfl e
  exact column_distinct lt hr e

theorem table_sound (h : valid g n = true) (qn : q < n) (hr : r ≤ q) :
    f q r = g q r := by
  induction q using Nat.strongRecOn generalizing r with
  | ind q iq =>
    induction r using Nat.strongRecOn with
    | ind r ir =>
      have u := (allLt_iff _ _).mp ((allLt_iff _ _).mp h q qn) r (by omega)
      change validCell g q r = true at u
      simp only [validCell] at u
      split at u
      next l =>
        obtain ⟨v,e⟩ := Bool.and_eq_true _ _ |>.mp u
        have a : Start (g q r) r :=
          ⟨of_decide_eq_true v,(iq _ l (by omega) (Nat.le_of_lt (of_decide_eq_true v))).trans
            (beq_iff_eq.mp e)⟩
        exact freeze a (Nat.le_of_lt l)
      next l =>
        simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at u
        obtain ⟨⟨⟨rp,old⟩,absent⟩,full⟩ := u
        have lo : q ≤ f q r := by
          apply Nat.le_of_not_lt
          intro z
          have a := frozen hr (by omega)
          have := a.1
          rcases old with e | le
          · omega
          have eq := iq (q-1) (by omega) (by omega) (show r ≤ q-1 by omega)
          have := freeze a (show f q r ≤ q-1 by omega)
          omega
        have b : forbidden f q r = forbidden g q r := by
          apply Nat.eq_of_testBit_eq
          intro i
          apply Bool.eq_iff_iff.mpr
          rw [forb_iff,forb_iff]
          have aa : ∀ t < q, f t (min r t) = g t (min r t) :=
            fun t ht => iq t ht (by omega) (Nat.min_le_right _ _)
          have bb : ∀ s < r, f q s = g q s := fun s hs => ir s hs (by omega)
          constructor
          · rintro (⟨t,l',a⟩ | ⟨s,l',a⟩)
            · exact .inl ⟨t,l',(aa t l').symm.trans a⟩
            · exact .inr ⟨s,l',(bb s l').symm.trans a⟩
          · rintro (⟨t,l',a⟩ | ⟨s,l',a⟩)
            · exact .inl ⟨t,l',(aa t l').trans a⟩
            · exact .inr ⟨s,l',(bb s l').trans a⟩
        by_cases less : f q r < g q r
        · have e := lower_filled full less
          have := lower hr
          rw [Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega :
            ¬ f q r < max q 1),Bool.or_false,←b] at e
          exact False.elim (unseen hr lo e)
        by_cases more : g q r < f q r
        · have v : (forbidden f q r).testBit (g q r) = true := by
            rw [forb_iff]
            rcases cover hr rp more with ⟨t,ht,e⟩ | a
            · exact .inl ⟨t,by omega,e⟩
            exact .inr a
          rw [b,absent] at v
          contradiction
        omega

end Chomp.Gate
