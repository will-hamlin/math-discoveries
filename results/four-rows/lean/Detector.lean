import ColumnGame

/-! Run a deterministic automaton on the original board. In parallel
keep all runs on boards obtainable by a strict move. A ticket 16*q+k
records the state q and the bits k still required in the next column
of the original board. There are no guesses about the opponent. -/
namespace Strip.Scan

structure Machine where
  table : Nat
  finals : Nat

/-- A row contains sixteen seven-bit destination indices. -/
def Machine.go (a : Machine) (i x : Nat) :=
  (a.table >>> (7 * (16*i+x))) &&& 127

def Machine.fin (a : Machine) (i : Nat) : Bool := (a.finals >>> i) &&& 1 == 1

def Machine.read (a : Machine) : Nat → List Nat → Nat
  | i, [] => i
  | i, x::xs => a.read (a.go i x) xs

def Machine.yes (a : Machine) (i : Nat) (xs : List Nat) := a.fin (a.read i xs) = true

def choices (x : Nat) : List Nat := (List.range 16).filter fun y => decide (sub x y)

theorem choices_iff {x y : Nat} : y ∈ choices x ↔ y < 16 ∧ sub x y := by
  simp [choices]

def ticket (a : Machine) (p x i y : Nat) := 16 * a.go i y + need p x y

theorem code_iff {a : Machine} {p x i y : Nat} (h : y < 16) :
    ticket a p x i y / 16 = a.go i y ∧ ticket a p x i y % 16 = need p x y := by
  have hm : need p x y < 16 := Nat.lt_of_le_of_lt (diff_sub _ _).le h
  unfold ticket
  omega

structure State where
  p : Nat
  i : Nat
  r : List Nat

def initial : State := ⟨16,0,[]⟩

/-- Alternatives that first differ in this column. -/
def start (a : Machine) (s : State) (x : Nat) :=
  ((choices x).filter fun y => x != y).map (ticket a (left s.p) x s.i)

/-- Alternatives that already differed in an earlier column. -/
def carry (a : Machine) (s : State) (x : Nat) :=
  (s.r.filter fun t => decide (sub (t%16) x)).flatMap fun t =>
    (choices x).map (ticket a (left s.p) x (t/16))

def advance (a : Machine) (s : State) (x : Nat) : State :=
  ⟨phase s.p x,a.go s.i x,start a s x ++ carry a s x⟩

def future (a : Machine) (p i : Nat) (xs : List Nat) : Prop :=
  ∃ ys, Grow p xs ys ∧ a.yes i ys

def strict (a : Machine) (p i : Nat) (xs : List Nat) : Prop :=
  ∃ ys, Grow p xs ys ∧ xs ≠ ys ∧ a.yes i ys

def usable (a : Machine) (p : Nat) (xs : List Nat) (t : Nat) : Prop :=
  sub (t%16) (xs.headD 0) ∧ future a p (t/16) xs

def possible (a : Machine) (s : State) (xs : List Nat) : Prop :=
  strict a (left s.p) s.i xs ∨ ∃ t ∈ s.r, usable a (left s.p) xs t

theorem use_ticket {a : Machine} {p x i y : Nat} {xs : List Nat} (h : y < 16) :
    usable a x xs (ticket a p x i y) ↔
      sub (need p x y) (xs.headD 0) ∧ future a x (a.go i y) xs := by
  have e := code_iff (a := a) (p := p) (x := x) (i := i) h
  rw [usable,e.1,e.2]

theorem left_phase (p : Nat) {x : Nat} (h : x < 16) : left (phase p x) = x := by
  by_cases g : p = 16 ∧ x = 0
  · simp [left,phase,g]
  · rw [phase,if_neg g,left,if_neg (by omega)]

theorem strict_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat} (h : x < 16) :
    strict a (left s.p) s.i (x::xs) ↔
    strict a x (a.go s.i x) xs ∨ ∃ t ∈ start a s x, usable a x xs t := by
  constructor
  · rintro ⟨ys,g,d,v⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,b,c,e⟩ := g
      by_cases eq : x = y
      · subst y
        exact Or.inl ⟨ys,e,fun k => d (congrArg (List.cons x) k),v⟩
      · refine Or.inr ⟨ticket a (left s.p) x s.i y,List.mem_map.mpr ⟨y,?_,rfl⟩,
          (use_ticket hy).mpr ⟨c,ys,e,v⟩⟩
        exact List.mem_filter.mpr ⟨choices_iff.mpr ⟨hy,b⟩,by simpa using eq⟩
  · rintro (⟨ys,g,d,v⟩|⟨t,m,u⟩)
    · have z : sub (need (left s.p) x x) (xs.headD 0) := by
        apply need_iff.mpr
        exact (((incl_left x (x <<< 1)).trans (incl_left _ _)).trans (incl_left _ _)).trans
          (incl_left _ _)
      exact ⟨x::ys,⟨h,sub_self _,z,g⟩,fun e => d (List.cons.inj e).2,v⟩
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨c,e⟩ := List.mem_filter.mp my
      obtain ⟨hy,b⟩ := choices_iff.mp c
      obtain ⟨l,ys,g,v⟩ := (use_ticket hy).mp u
      have neq : x ≠ y := by simpa using e
      exact ⟨y::ys,⟨hy,b,l,g⟩,fun f => neq (List.cons.inj f).1,v⟩

theorem carry_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat} :
    (∃ t ∈ s.r, usable a (left s.p) (x::xs) t) ↔
    ∃ t ∈ carry a s x, usable a x xs t := by
  constructor
  · rintro ⟨t,m,h,ys,g,v⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,b,c,e⟩ := g
      refine ⟨ticket a (left s.p) x (t/16) y,?_,(use_ticket hy).mpr ⟨c,ys,e,v⟩⟩
      exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,
        List.mem_map.mpr ⟨y,choices_iff.mpr ⟨hy,b⟩,rfl⟩⟩
  · rintro ⟨t,m,u⟩
    obtain ⟨k,mk,mt⟩ := List.mem_flatMap.mp m
    obtain ⟨mk,e⟩ := List.mem_filter.mp mk
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mt
    obtain ⟨hy,b⟩ := choices_iff.mp my
    obtain ⟨l,ys,g,v⟩ := (use_ticket hy).mp u
    exact ⟨k,mk,of_decide_eq_true e,y::ys,⟨hy,b,l,g⟩,v⟩

theorem possible_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat} (h : x < 16) :
    possible a s (x::xs) ↔ possible a (advance a s x) xs := by
  rw [possible,strict_cons h,carry_cons,possible]
  simp only [advance,left_phase _ h,List.mem_append]
  grind

end Strip.Scan
