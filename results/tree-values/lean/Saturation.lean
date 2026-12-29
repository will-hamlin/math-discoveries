import Front

/-! If every hidden vertex can be uncovered next turn, and at least
as many free vertices as hidden ones remain, the value reaches the
absolute maximum. No independence among hidden vertices is required. -/
namespace StoneValues.Graph
open Classical
noncomputable section
variable {V : Type} {E : Graph V} {p q : SetOf V}

def Near (E : Graph V) (p : SetOf V) :=
  ∀ x, E.Hidden p x → ∃ y, E.Ready p y ∧ E x y

theorem Near.follows (h : E.Near p) (l : sub p q) : E.Near q := by
  intro x u
  obtain ⟨y,a,b⟩ := h x (old l u)
  exact ⟨y,stay l a (fun t => u.2 ⟨y,t,b⟩),b⟩

theorem Near.cleared (h : E.Near p) (l : sub p q) (u : sub (E.Busy p) q) :
    ∀ x, ¬E.Hidden q x := by
  intro x a
  have d := old l a
  obtain ⟨y,b,c⟩ := h x d
  have m : E.Busy p y := ⟨b,fun t => t.2 x c d⟩
  exact a.2 ⟨y,u y m,c⟩

variable [Covered V]

theorem hit (E : Graph V) (p : SetOf V) (h : E.Near p)
    (l : size (E.Hidden p)≤size (E.Free p)) (z : Nat) (lo : size (E.Hidden p)≤z)
    (hi : z<left p) :
    ∃ q, E.Move p q ∧ left q=z ∧ size (E.Hidden q)≤size (E.Free q) := by
  have a := split_sizes E p
  by_cases e : left p-z≤size (E.Busy p)
  · obtain ⟨b,subb,n⟩ := pick e
    have ready : sub b (E.Ready p) := fun x t => (subb x t).1
    obtain ⟨m,len⟩ := play_size ready (by omega)
    have shrink := monotone (P:=E.Hidden (take p b)) (Q:=E.Hidden p)
      (fun _ u => old m.1 u)
    have grow := monotone (P:=E.Free p) (Q:=E.Free (take p b))
      (fun x t => keep m.1 t (fun y => (subb x (y.resolve_left t.1.1)).2 t))
    exact ⟨_,m,by omega,by omega⟩
  · obtain ⟨u,subu,n⟩ := pick (P:=E.Free p)
      (show left p-z-size (E.Busy p)≤size (E.Free p) by omega)
    let b := fun x => E.Busy p x ∨ u x
    have len : size b=size (E.Busy p)+size u :=
      add (fun x t r => t.2 (subu x r)) (fun _ => Iff.rfl)
    have ready : sub b (E.Ready p) :=
      fun x t => t.elim And.left (fun d => (subu x d).1)
    obtain ⟨m,v⟩ := play_size ready (by omega)
    have empty : size (E.Hidden (take p b))=0 :=
      zero.mpr (h.cleared m.1 (fun _ t => .inr (.inl t)))
    exact ⟨_,m,by omega,by omega⟩

theorem full (E : Graph V) (p : SetOf V) (h : E.Near p)
    (l : size (E.Hidden p)≤size (E.Free p)) : E.score p=left p := by
  induction eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have b := bound E p
    have f := free_bound E p
    apply byContradiction
    intro no
    obtain ⟨q,m,e,d⟩ := hit E p h l (E.score p) (by omega) (by omega)
    have u := ih (left q) (by omega) q (h.follows m.1) d rfl
    exact changes m (u.trans e)

theorem clear (E : Graph V) (p : SetOf V) (h : ∀ x, ¬E.Hidden p x) :
    E.score p=left p :=
  full E p (fun x t => (h x t).elim) (by rw [zero.mpr h]; exact Nat.zero_le _)

end
end StoneValues.Graph
