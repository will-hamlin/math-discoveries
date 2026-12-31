import Many

/-! Selective compounds with one arbitrary Nim heap. The kernel
algorithm below runs on the original game without any heap coordinate. -/
namespace Selective

open Many
open scoped Classical

variable {α : Type} (R : Arena α)

/-- A vertex is selected if and only if none of its eligible children
is selected. Depth makes the directed kernel unique. -/
def Pick (b : α → Nat) (x : α) : Prop :=
  ¬ ∃ y, ∃ _h : R.turn x y, b y ≤ b x ∧ Pick b y
termination_by R.depth x
decreasing_by exact R.down _h

noncomputable def count : Nat → α → Nat
  | 0 => fun _ => 0
  | t+1 => fun x => count t x + if Pick R (count t) x then 1 else 0

noncomputable abbrev V (k : Nat) (x : α) := F R k x 0

def Ready (b : α → Nat) (t : Nat) :=
  ∀ x, (∀ i, i<b x → V R i x<t) ∧ t≤V R (b x) x

variable {R} {x y : α} {i j k t : Nat} {b : α → Nat}

theorem crossing (ok : Ready R b t) (e : V R i x=t) : i=b x := by
  have h := ok x
  by_cases lt : i<b x
  · have := h.1 i lt
    omega
  by_cases gt : b x<i
  · have u : V R (b x) x < V R i x := strict gt _ _
    omega
  omega

theorem selected (ok : Ready R b t) (x : α) : Pick R b x ↔ V R (b x) x=t := by
  induction eq : R.depth x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [Pick]
    constructor
    · intro no
      have := (ok x).2
      by_cases e : t < V R (b x) x
      · obtain ⟨i,y,j,m,v⟩ := found e
        cases m with
        | first h =>
          have u : V R i x=t := v
          have := (ok x).1 i h
          omega
        | last _ h => omega
        | game le h =>
          have a := R.down h
          have same := crossing ok (x:=y) (i:=i) v
          subst i
          exact False.elim (no ⟨y,h,le,(ih _ (by omega) y rfl).mpr v⟩)
      · omega
    · rintro e ⟨y,h,l,p⟩
      have := R.down h
      have t := (ih _ (by omega) y rfl).mp p
      exact miss (.game l h) (t.trans e.symm)

theorem ready (R : Arena α) (t : Nat) : Ready R (count R t) t := by
  induction t with
  | zero => exact fun x => ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),Nat.zero_le _⟩
  | succ t ih =>
    intro x
    have e := selected ih x
    have u := ih x
    by_cases h : Pick R (count R t) x
    · have f := e.mp h
      simp only [count,if_pos h]
      constructor
      · intro i l
        by_cases w : i=count R t x
        · rw [w,f]; omega
        have := u.1 i (by omega)
        omega
      · have g : V R (count R t x) x < V R (count R t x+1) x :=
          strict (by omega) _ _
        omega
    · have ne : V R (count R t x) x ≠ t := fun r => h (e.mpr r)
      simp only [count,if_neg h,Nat.add_zero]
      exact ⟨fun i l => Nat.lt_succ_of_lt (u.1 i l),by omega⟩

theorem round (R : Arena α) (t : Nat) (x : α) :
    Pick R (count R t) x ↔ V R (count R t x) x=t := selected (ready R t) x

theorem below (R : Arena α) (t k : Nat) (x : α) :
    k < count R t x ↔ V R k x<t := by
  have h := ready R t x
  refine ⟨h.1 k,?_⟩
  intro e
  by_cases l : count R t x ≤ k
  · have a : V R (count R t x) x + (k-count R t x) ≤ V R k x := step l _ _
    omega
  omega

theorem small (R : Arena α) (t : Nat) (x : α) : count R t x ≤ t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    simp only [count]
    split <;> omega


def Periodic {β : Type} (f : Nat → β) :=
  ∃ m p, 0<p ∧ ∀ n, m≤n → f (n+p)=f n

theorem repeatBy {β : Type} {m p : Nat} {f : Nat → β}
    (h : ∀ n, m≤n → f (n+p)=f n) (b n : Nat) (l : m≤n) :
    f (n+b*p)=f n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h _ (by omega),ih]

theorem together {β : Type} (f : Nat → Nat → β) (t : Nat)
    (h : ∀ i, i<t → Periodic (f i)) :
    ∃ m p, 0<p ∧ ∀ n, m≤n → ∀ i, i<t → f i (n+p)=f i n := by
  induction t with
  | zero => exact ⟨0,1,by decide,fun n _ i l => by omega⟩
  | succ t ih =>
    obtain ⟨m,p,a,u⟩ := ih fun i l => h i (by omega)
    obtain ⟨b,q,d,v⟩ := h t (by omega)
    refine ⟨m+b,p*q,Nat.mul_pos a d,?_⟩
    intro n r i l
    by_cases e : i=t
    · subst i
      exact repeatBy v p n (by omega)
    · rw [Nat.mul_comm]
      exact repeatBy (m:=m) (p:=p) (f:=f i) (fun j w => u j w i (by omega)) q n (by omega)

theorem bounded {f : Nat → Nat} (h : Periodic f) : ∃ t, ∀ n, f n<t := by
  obtain ⟨m,p,a,u⟩ := h
  have fin (w : Nat) : ∃ t, ∀ n, n<w → f n<t := by
    induction w with
    | zero => exact ⟨0,fun n l => by omega⟩
    | succ w ih =>
      obtain ⟨t,v⟩ := ih
      refine ⟨t+f w+1,?_⟩
      intro n l
      by_cases nw : n=w
      · rw [nw]
        omega
      have := v n (by omega)
      omega
  obtain ⟨t,v⟩ := fin (m+p)
  refine ⟨t,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<m+p
    · exact v n l
    have e := u (n-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [e]
    exact ih _ (by omega)

/-- An exact test on the original graph. Periods may depend on the
round, and a separate condition prevents all hits escaping to infinity. -/
theorem classification (R : Arena α) (root : Nat → α) :
    (∀ k, Periodic (fun n => V R k (root n))) ↔
    (∀ t, Periodic (fun n => count R t (root n))) ∧
    (∀ k, ∃ t, ∀ n, k<count R t (root n)) := by
  constructor
  · intro h
    constructor
    · intro t
      obtain ⟨m,p,l,e⟩ := together (fun k n => V R k (root n)) t (fun k _ => h k)
      refine ⟨m,p,l,?_⟩
      intro n u
      have f (i) (hi : i<t) :
          i<count R t (root (n+p)) ↔ i<count R t (root n) := by
        have eq : V R i (root (n+p)) = V R i (root n) := e n u i hi
        rw [below,below,eq]
      have a := small R t (root (n+p))
      have b := small R t (root n)
      change count R t (root (n+p)) = count R t (root n)
      by_cases x : count R t (root n) < count R t (root (n+p))
      · exact False.elim (Nat.lt_irrefl _ ((f _ (by omega)).mp x))
      by_cases y : count R t (root (n+p)) < count R t (root n)
      · exact False.elim (Nat.lt_irrefl _ ((f _ (by omega)).mpr y))
      omega
    · intro k
      obtain ⟨t,v⟩ := bounded (h k)
      exact ⟨t,fun n => (below _ _ _ _).mpr (v n)⟩
  · rintro ⟨h,wide⟩ k
    obtain ⟨t,v⟩ := wide k
    obtain ⟨m,p,l,e⟩ := together (fun i n => count R i (root n)) (t+1) (fun i _ => h i)
    refine ⟨m,p,l,?_⟩
    intro n u
    have f (i) (hi : i<t+1) :
        V R k (root (n+p))<i ↔ V R k (root n)<i := by
      have eq : count R i (root (n+p)) = count R i (root n) := e n u i hi
      rw [← below,← below,eq]
    have a := (below _ _ _ _).mp (v (n+p))
    have b := (below _ _ _ _).mp (v n)
    have := f (V R k (root n)) (by omega)
    have := f (V R k (root (n+p))) (by omega)
    change V R k (root (n+p)) = V R k (root n)
    omega

end Selective
