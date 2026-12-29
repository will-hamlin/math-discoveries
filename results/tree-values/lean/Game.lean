import Counting

/-! The first move places one stone. Later moves may take any nonempty
subset of the vertices adjacent to the old occupied set. The mex exists
even for arbitrary adjacency relations on a finite set. -/
namespace StoneValues
open Classical
noncomputable section

def Mex (P : Nat → Prop) (x : Nat) :=
  ¬P x ∧ ∀ y, y<x → P y

theorem Mex.unique {P : Nat → Prop} {x y : Nat} (a : Mex P x) (b : Mex P y) : x=y := by
  have l : ¬x<y := fun h => a.1 (b.2 x h)
  have r : ¬y<x := fun h => b.1 (a.2 y h)
  omega

theorem exists_mex {P : Nat → Prop} {n : Nat} (h : ¬P n) : ∃ x, Mex P x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : ∀ m, m<n → P m
    · exact ⟨_,h,u⟩
    · apply byContradiction
      intro no
      exact u (fun m l => byContradiction (fun t => no (ih m l t)))

def mex (P : Nat → Prop) : Nat :=
  if h : ∃ x, Mex P x then choose h else 0

theorem spec {P : Nat → Prop} {n : Nat} (h : ¬P n) : Mex P (mex P) := by
  rw [mex,dif_pos (exists_mex h)]
  exact choose_spec _

abbrev Graph (V : Type) := V → V → Prop

namespace Graph
variable {V : Type} (E : Graph V) (p q : SetOf V)

def Touch (x : V) := ∃ y, p y ∧ E x y
def Ready (x : V) := ¬p x ∧ E.Touch p x
def Hidden (x : V) := ¬p x ∧ ¬E.Touch p x
def Free (x : V) := E.Ready p x ∧ ∀ y, E y x → ¬E.Hidden p y
def Move := sub p q ∧ p≠q ∧ ∀ x, q x → ¬p x → E.Ready p x
def single (x : V) : SetOf V := fun y => y=x
def vacant (p : SetOf V) : SetOf V := fun x => ¬p x
def fresh (p q : SetOf V) : SetOf V := fun x => q x ∧ ¬p x

variable {E p q}
theorem step_exists (h : E.Move p q) : ∃ x, q x ∧ ¬p x := by
  apply byContradiction
  intro u
  exact h.2.1 (funext (fun v => propext
    ⟨h.1 v,fun a => byContradiction (fun b => u ⟨_,a,b⟩)⟩))

theorem disjoint (h : E.Ready p x) : ¬E.Hidden p x := fun u => u.2 h.2

theorem old {x : V} (h : sub p q) (u : E.Hidden q x) : E.Hidden p x :=
  ⟨fun a => u.1 (h x a),by rintro ⟨y,b,c⟩; exact u.2 ⟨y,h _ b,c⟩⟩

theorem ready_or_hidden {x : V} (e : ¬p x) : E.Ready p x ∨ E.Hidden p x := by
  by_cases u : E.Touch p x
  · exact .inl ⟨e,u⟩
  · exact .inr ⟨e,u⟩

theorem stay {x : V} (e : sub p q) (r : E.Ready p x) (u : ¬q x) : E.Ready q x := by
  obtain ⟨_,y,b,c⟩ := r
  exact ⟨u,y,e y b,c⟩

theorem keep {x : V} (e : sub p q) (r : E.Free p x) (u : ¬q x) : E.Free q x :=
  ⟨stay e r.1 u,fun y b h => r.2 y b (old e h)⟩

theorem untouched {x : V} (m : E.Move p q) (u : E.Hidden p x) : ¬q x :=
  fun b => disjoint (m.2.2 x b u.1) u

variable [Covered V]

def left (p : SetOf V) := size (vacant p)

theorem lowers (m : E.Move p q) : left q<left p := by
  obtain ⟨x,h,g⟩ := step_exists m
  exact strict (P:=vacant q) (Q:=vacant p) (fun v t s => t (m.1 v s))
    (x:=x) (fun w => w h) g

theorem subtraction (a : sub p q) : left p=left q+size (fresh p q) := by
  apply add (P:=vacant q) _ _
  · exact fun _ x y => x y.1
  · intro x
    simp only [vacant,fresh]
    by_cases l : q x
    · simp [l]
    · have u : ¬p x := fun w => l (a _ w)
      simp [u,l]

def score {V : Type} [Covered V] (E : Graph V) (p : SetOf V) : Nat :=
  mex (fun z => ∃ q, ∃ _h : E.Move p q, score E q=z)
termination_by left p
decreasing_by exact lowers (by assumption)

variable (E p) in
def Reach (z : Nat) := ∃ q, E.Move p q ∧ E.score q=z

theorem recur (E : Graph V) (p : SetOf V) :
    Mex (E.Reach p) (E.score p) ∧ E.score p≤left p := by
  induction measure_eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have e : ¬E.Reach p n := by
      rintro ⟨q,m,h⟩
      have l := lowers m
      have u := (ih (left q) (by omega) q rfl).2
      omega
    have f := spec e
    have u : E.score p=mex (E.Reach p) := by
      rw [score]
      unfold Reach
      simp
    rw [u]
    exact ⟨f,Nat.le_of_not_gt (fun h => e (f.2 n h))⟩

theorem rule (E : Graph V) (p : SetOf V) : Mex (E.Reach p) (E.score p) := (recur _ _).1
theorem bound (E : Graph V) (p : SetOf V) : E.score p≤left p := (recur _ _).2

theorem changes (m : E.Move p q) : E.score q≠E.score p :=
  fun e => (rule E p).1 ⟨q,m,e⟩

def Loss {V : Type} [Covered V] (E : Graph V) (p : SetOf V) : Prop := ∀ q, E.Move p q → ¬Loss E q
termination_by left p
decreasing_by exact lowers (by assumption)

theorem loss (E : Graph V) (p : SetOf V) : E.Loss p ↔ E.score p=0 := by
  induction measure_eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have next_step {q : SetOf V} (m : E.Move p q) : E.Loss q ↔ E.score q=0 :=
      ih _ (measure_eq ▸ lowers m) q rfl
    rw [Loss]
    constructor
    · intro t
      apply byContradiction
      intro no
      obtain ⟨q,m,h⟩ := (rule E p).2 _ (Nat.pos_of_ne_zero no)
      exact t q m ((next_step m).mpr h)
    · intro e q m h
      exact changes m (((next_step m).mp h).trans e.symm)

variable (E)
def Starts (z : Nat) := ∃ x, E.score (single x)=z
def value := mex E.Starts
def First := ∃ x, E.Loss (single x)

theorem opening : Mex E.Starts E.value := by
  apply spec (n:=size (fun _ : V => True)+1)
  rintro ⟨x,e⟩
  have a := bound E (single x)
  have b := monotone (P:=vacant (single x)) (Q:=fun _ => True) (fun _ _ => trivial)
  unfold left at a
  omega

theorem first : E.First ↔ E.value≠0 := by
  constructor
  · rintro ⟨x,h⟩ e
    exact (opening E).1 ⟨x,((loss E _).mp h).trans e.symm⟩
  · intro n
    obtain ⟨x,h⟩ := (opening E).2 0 (Nat.pos_of_ne_zero n)
    exact ⟨x,(loss E _).mpr h⟩

end Graph
end
end StoneValues
