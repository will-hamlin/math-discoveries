import Game

/-! Free sites create no new choices. Removing any nonempty set of
them strictly lowers the value, since every reply was already legal. -/
namespace StoneValues.Graph
open Classical
noncomputable section

variable {V : Type} {E : Graph V} {p q r : SetOf V} {x y : V}

def take (p a : SetOf V) : SetOf V := fun x => p x ∨ a x
def Busy (E : Graph V) (p : SetOf V) (x : V) := E.Ready p x ∧ ¬E.Free p x

theorem can {a : SetOf V} (l : sub a (E.Ready p)) (n : ∃ x, a x) :
    E.Move p (take p a) := by
  refine ⟨fun v t => .inl t,?_,fun v t u => l v (t.resolve_left u)⟩
  obtain ⟨x,e⟩ := n
  intro f
  exact (l x e).1 (show p x from f.symm ▸ (show take p a x from .inr e))

theorem diff {a : SetOf V} (l : sub a (E.Ready p)) : fresh p (take p a)=a := by
  funext x
  exact propext ⟨fun t => t.1.resolve_left t.2,fun h => ⟨.inr h,(l x h).1⟩⟩

theorem after_free (h : E.Move p q) (u : sub (fresh p q) (E.Free p))
    (a : E.Ready q x) : E.Ready p x := by
  have l : ¬p x := fun e => a.1 (h.1 x e)
  rcases ready_or_hidden (E:=E) l with t|t
  · exact t
  obtain ⟨y,b,e⟩ := a.2
  have j : ¬p y := fun c => t.2 ⟨y,c,e⟩
  exact False.elim ((u y ⟨b,j⟩).2 x e t)

theorem combine (h : E.Move p q) (u : sub (fresh p q) (E.Free p))
    (m : E.Move q r) : E.Move p r := by
  refine ⟨fun v a => m.1 v (h.1 v a),?_,?_⟩
  · obtain ⟨v,e,l⟩ := step_exists h
    intro g
    exact l (g.symm ▸ m.1 v e)
  · intro v b c
    by_cases a : q v
    · exact h.2.2 _ a c
    · exact after_free h u (m.2.2 _ b a)

variable [Covered V]

theorem remove_free (h : E.Move p q) (u : sub (fresh p q) (E.Free p)) :
    E.score q<E.score p := by
  have ne := changes h
  apply Nat.lt_of_le_of_ne _ ne
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨r,m,e⟩ := (rule E q).2 _ l
  exact changes (combine h u m) e

theorem split_sizes (E : Graph V) (p : SetOf V) :
    left p=size (E.Busy p)+size (E.Free p)+size (E.Hidden p) := by
  have c : size (E.Ready p)=size (E.Busy p)+size (E.Free p) := by
    apply add (fun _ u => u.2)
    intro v
    constructor
    · intro hv
      by_cases e : E.Free p v
      · exact .inr e
      · exact .inl ⟨hv,e⟩
    · exact fun h => h.elim And.left And.left
  rw [←c]
  exact add (fun _ h => disjoint h)
    (fun _ => ⟨fun h => ready_or_hidden h,fun h => h.elim And.left And.left⟩)

theorem play_size {a : SetOf V} (l : sub a (E.Ready p)) (h : 0<size a) :
    E.Move p (take p a) ∧ left p=left (take p a)+size a := by
  have m := can l (pos.mp h)
  exact ⟨m,by rw [subtraction m.1,diff l]⟩

theorem free_bound (E : Graph V) (p : SetOf V) : size (E.Free p)≤E.score p := by
  induction h : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases f : size (E.Free p)=0
    · omega
    obtain ⟨x,a⟩ := pos.mp (Nat.pos_of_ne_zero f)
    let q := take p (fun v => v=x)
    have one : sub (fun v => v=x) (E.Free p) := by rintro v rfl; exact a
    have ready : sub (fun v => v=x) (E.Ready p) := fun v l => (one v l).1
    have m : E.Move p q := can ready ⟨x,rfl⟩
    have t := remove_free m (by rw [show fresh p q=_ from diff ready]; exact one)
    have s := ih (left q) (by rw [←h]; exact lowers m) q rfl
    have e : sub (E.Free p) (fun v => E.Free q v ∨ v=x) := by
      intro v l
      by_cases u : v=x
      · exact .inr u
      · exact .inl (keep m.1 l (fun b => u (b.resolve_left l.1.1)))
    have b := monotone e
    rw [plus x (P:=E.Free q) (fun v => v.1.1 (.inr rfl))] at b
    omega

theorem close {a : SetOf V} (u : sub a (E.Free p)) : size a≤E.score p :=
  Nat.le_trans (monotone u) (free_bound _ _)

theorem lower {n : Nat} (f : Fin n → V)
    (inj : ∀ i j, f i=f j → i=j) (h : ∀ i, E.Free p (f i)) :
    n≤E.score p := Nat.le_trans (at_least (P:=E.Free p) f inj h) (free_bound _ _)

end
end StoneValues.Graph
