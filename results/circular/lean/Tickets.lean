import Separation

/-! Strict alternatives on a prefix keep a ticket (q,k). The first
component is their machine state, the second the rows still needed in
the next old column. A rejected sink can be discarded for good. -/
open Chain
namespace Circular

theorem choices_iff {x y : Nat} : y ∈ choices x ↔ y < 8 ∧ sub x y := by
  simp [choices]

theorem code_iff {a : Machine} {p x i y : Nat} (h : y < 8) :
    ticket a p x i y / 8 = a.go i y ∧ ticket a p x i y % 8 = need graph p x y := by
  have hm : need graph p x y < 8 := Nat.lt_of_le_of_lt (diff_sub _ _).le h
  unfold ticket
  rw [Nat.mul_add_div (by decide : 0 < 8),Nat.div_eq_of_lt hm,Nat.mul_add_mod,Nat.mod_eq_of_lt hm]
  exact ⟨rfl,rfl⟩

def future (a : Machine) (f p i : Nat) (xs : List Nat) : Prop :=
  ∃ ys, Update f p xs ys ∧ a.yes i ys

def strict (a : Machine) (f p i : Nat) (xs : List Nat) : Prop :=
  ∃ ys, Update f p xs ys ∧ xs ≠ ys ∧ a.yes i ys

def usable (a : Machine) (f p : Nat) (xs : List Nat) (t : Nat) : Prop :=
  sub (t % 8) (xs.headD f) ∧ future a f p (t / 8) xs

def possible (a : Machine) (f : Nat) (s : State) (xs : List Nat) : Prop :=
  strict a f s.p s.i xs ∨ ∃ t ∈ s.r, usable a f s.p xs t

variable {f : Nat}

theorem use_ticket {a : Machine} {p x i y : Nat} {xs : List Nat} (h : y < 8) :
    usable a f x xs (ticket a p x i y) ↔
      sub (need graph p x y) (xs.headD f) ∧ future a f x (a.go i y) xs := by
  have e := code_iff (a := a) (p := p) (x := x) (i := i) h
  rw [usable,e.1,e.2]

theorem strict_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat} (h : x < 8) :
    strict a f s.p s.i (x::xs) ↔
    strict a f x (a.go s.i x) xs ∨ ∃ t ∈ launch a s x, usable a f x xs t := by
  constructor
  · rintro ⟨ys,g,d,v⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,b,c,e⟩ := g
      by_cases eq : x = y
      · subst y
        exact Or.inl ⟨ys,e,fun k => d (congrArg (List.cons x) k),v⟩
      · refine Or.inr ⟨ticket a s.p x s.i y,List.mem_map.mpr ⟨y,?_,rfl⟩,
          (use_ticket hy).mpr ⟨c,ys,e,v⟩⟩
        exact List.mem_filter.mpr ⟨choices_iff.mpr ⟨hy,b⟩,by simpa using eq⟩
  · rintro (⟨ys,g,d,v⟩|⟨t,m,u⟩)
    · have z : sub (need graph s.p x x) (xs.headD f) := by
        exact same_ok ..
      exact ⟨x::ys,⟨h,sub_self _,z,g⟩,fun e => d (List.cons.inj e).2,v⟩
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨c,e⟩ := List.mem_filter.mp my
      obtain ⟨hy,b⟩ := choices_iff.mp c
      obtain ⟨l,ys,g,v⟩ := (use_ticket hy).mp u
      have neq : x ≠ y := by simpa using e
      exact ⟨y::ys,⟨hy,b,l,g⟩,fun f => neq (List.cons.inj f).1,v⟩

theorem carry_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat} :
    (∃ t ∈ s.r, usable a f s.p (x::xs) t) ↔
    ∃ t ∈ carry a s x, usable a f x xs t := by
  constructor
  · rintro ⟨t,m,h,ys,g,v⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,b,c,e⟩ := g
      refine ⟨ticket a s.p x (t / 8) y,?_,(use_ticket hy).mpr ⟨c,ys,e,v⟩⟩
      exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,
        List.mem_map.mpr ⟨y,choices_iff.mpr ⟨hy,b⟩,rfl⟩⟩
  · rintro ⟨t,m,u⟩
    obtain ⟨k,mk,mt⟩ := List.mem_flatMap.mp m
    obtain ⟨mk,e⟩ := List.mem_filter.mp mk
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mt
    obtain ⟨hy,b⟩ := choices_iff.mp my
    obtain ⟨l,ys,g,v⟩ := (use_ticket hy).mp u
    exact ⟨k,mk,of_decide_eq_true e,y::ys,⟨hy,b,l,g⟩,v⟩


structure Sink (a : Machine) : Prop where
  reject : a.fin 1 = false
  loop : ∀ x, x < 8 → a.go 1 x = 1

theorem Sink.failed {a : Machine} {p : Nat} {xs : List Nat} (h : Sink a) :
    ¬ future a f p 1 xs := by
  induction xs generalizing p with
  | nil =>
    rintro ⟨ys,c,z⟩
    cases ys with
    | nil => simp [Machine.yes,Machine.read,h.reject] at z
    | cons _ _ => contradiction
  | cons x xs ih =>
    rintro ⟨ys,c,z⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [Machine.yes,Machine.read,h.loop _ c.1] at z
      exact ih (p:=x) ⟨ys,c.2.2.2,z⟩

theorem possible_cons {a : Machine} {s : State} {x : Nat} {xs : List Nat}
    (b : Nat) (hs : Sink a) (h : x < 8) :
    possible a f s (x::xs) ↔ possible a f (step a s x b) xs := by
  rw [possible,strict_cons h,carry_cons,possible]
  have ok (t : Nat) (hu : usable a f x xs t) : (t / 8 != 1) = true := by
    have o := hu.2
    apply bne_iff_ne.mpr
    intro e
    rw [e] at o
    exact hs.failed o
  simp only [step,List.mem_filter,List.mem_append]
  grind

end Circular
