import Moves

/-! Any table that covers its moves and passes every local mex test is sound. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {n w : Nat}
abbrev Book (w : Nat) := Fin (w+1) → List (Nat × Nat)

def find (B : Book w) (a : Nat) : Nat :=
  match (B ⟨a%(w+1),Nat.mod_lt _ (by omega)⟩).find? (fun e => e.1==a) with
  | none => 0
  | some e => e.2+1

def check (g : Rows n) (B : Book w) (a : Nat) : Bool :=
  let t := find B a
  let ys := (runs g a).map (find B)
  (ys.all fun j => 0<j && j != t) &&
    ((List.range (t-1)).all fun x => ys.contains (x+1))

def Checks (g : Rows n) (B : Book w) : Prop :=
  ∀ i, (B i).all (fun e => check g B e.1)=true

theorem found {g : Rows n} {B : Book w} (k : Checks g B) (a : Nat) (h : 0<find B a) :
    check g B a=true := by
  unfold find at h
  split at h
  · omega
  · next e l =>
    have t := List.mem_of_find?_eq_some l
    have r := List.find?_some l
    have u : e.1=a := eq_of_beq r
    exact u ▸ (List.all_eq_true.mp (k _) _ t : check g B e.1=true)

theorem choices_ok {g : Rows n} {B : Book w} (k : Checks g B) (a : Nat) (h : 0<find B a) :
    (∀ b ∈ runs g a, 0<find B b ∧ find B b≠find B a) ∧
      ∀ x, x<find B a-1 → ∃ b ∈ runs g a, find B b=x+1 := by
  have u := found k a h
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne,
    List.contains_iff_mem,List.mem_range] at u
  exact ⟨fun b t => u.1 _ (List.mem_map_of_mem t),fun x l => List.mem_map.mp (u.2 x l)⟩

theorem correct {g : Rows n} {B : Book w} (k : Checks g B) (a : Nat) (h : 0<find B a) :
    (board g).score (marks n a)=find B a-1 := by
  induction len : left (marks n a) using Nat.strongRecOn generalizing a with
  | ind v ih =>
    have ok := choices_ok k a h
    have one (b) (t : b ∈ runs g a) :
        (board g).Move (marks n a) (marks n b) :=
      (transitions g _ _).mpr ⟨b,t,rfl⟩
    have child (b) (t : b ∈ runs g a) : (board g).score (marks n b)=find B b-1 :=
      ih _ (len ▸ lowers (one b t)) b (ok.1 b t).1 rfl
    apply (rule _ _).unique
    constructor
    · rintro ⟨q,m,e⟩
      obtain ⟨b,t,rfl⟩ := (transitions g _ _).mp m
      have c := child b t
      have d := ok.1 b t
      omega
    · intro x l
      obtain ⟨b,t,m⟩ := ok.2 x l
      exact ⟨_,one b t,(child b t).trans (by omega)⟩

theorem start {g : Rows n} {B : Book w} (k : Checks g B) (i : Fin n)
    (h : 0<find B (2^i.val)) : (board g).score (single i)=find B (2^i.val)-1 := by
  rw [←one_mark i]
  exact correct k _ h

end
end StoneValues.Thin
