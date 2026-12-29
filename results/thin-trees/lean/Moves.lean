import Degree

/-! Enumerate the actual legal moves as integer masks. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {n : Nat}

instance finCovered (k : Nat) : Covered (Fin k) :=
  ⟨List.finRange k,by simp⟩

abbrev Rows (n : Nat) := Fin n → List (Fin n)
def board (g : Rows n) : Graph (Fin n) := fun x y => y ∈ g x
def marks (n a : Nat) : SetOf (Fin n) := fun i => a.testBit i.val=true

def accessible (g : Rows n) (a : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun i => !a.testBit i.val && (g i).any (fun j => a.testBit j.val))

def together (a : Nat) (ys : List (Fin n)) : Nat :=
  ys.foldr (fun i b => b ||| (2^i.val)) a

def runs (g : Rows n) (a : Nat) : List Nat :=
  ((picks (accessible g a)).filter fun l => !l.isEmpty).map (together a)

theorem turn {a : Nat} {g : Rows n} {x : Fin n} :
    x ∈ accessible g a ↔ (board g).Ready (marks n a) x := by
  simp only [accessible,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    Bool.not_eq_true',List.any_eq_true,Ready,Touch,marks,board]
  constructor
  · rintro ⟨l,y,v,h⟩; exact ⟨by simp [l],y,h,v⟩
  · rintro ⟨l,y,h,v⟩; exact ⟨by simpa using l,y,v,h⟩

theorem together_spec (a : Nat) (ys : List (Fin n)) (x : Fin n) :
    marks n (together a ys) x ↔ marks n a x ∨ x ∈ ys := by
  induction ys with
  | nil => simp [together]
  | cons y ys ih =>
    change marks n (together a ys ||| 2^y.val) x ↔ _
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ← Fin.ext_iff,List.mem_cons] at *
    rw [ih]
    simp only [eq_comm (a:=y),or_assoc]
    exact or_congr_right or_comm

theorem transitions (g : Rows n) (a : Nat) (q : SetOf (Fin n)) :
    (board g).Move (marks n a) q ↔ ∃ b ∈ runs g a, marks n b=q := by
  constructor
  · intro m
    have h : ∀ x, fresh (marks n a) q x → x ∈ accessible g a :=
      fun x v => turn.mpr (m.2.2 x v.1 v.2)
    obtain ⟨ys,k,l⟩ := all_picks h
    obtain ⟨i,u,v⟩ := step_exists m
    have e : ys.isEmpty=false := by
      have t := (l i).mpr ⟨u,v⟩
      cases ys <;> simp_all
    refine ⟨together a ys,List.mem_map.mpr ⟨ys,List.mem_filter.mpr ⟨k,by simp [e]⟩,rfl⟩,?_⟩
    funext x; apply propext; rw [together_spec,l]
    exact ⟨fun z => z.elim (m.1 x) And.left,
      fun z => or_iff_not_imp_left.mpr (fun d => ⟨z,d⟩)⟩
  · rintro ⟨b,t,rfl⟩
    obtain ⟨ys,w,rfl⟩ := List.mem_map.mp t
    obtain ⟨u,v⟩ := List.mem_filter.mp w
    have subready : sub (fun x => x ∈ ys) ((board g).Ready (marks n a)) :=
      fun x k => turn.mp (subset_picks u k)
    have ne : ∃ x, x ∈ ys := by cases ys <;> simp_all
    have eq : marks n (together a ys)=take (marks n a) (fun x => x ∈ ys) :=
      funext (fun x => propext (together_spec _ _ _))
    rw [eq]
    exact can subready ne

theorem one_mark (i : Fin n) : marks n (2^i.val)=single i := by
  funext x
  simp [marks,Nat.testBit_two_pow,single,←Fin.ext_iff,eq_comm]

end
end StoneValues.Thin
