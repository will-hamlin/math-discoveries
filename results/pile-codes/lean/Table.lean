import Piles

/-! Verify finite value certificates by checking the mex at each position. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def moves : List Nat → List (List Nat)
  | [] => []
  | 0::x => (moves x).map (0::·)
  | (n+1)::x => (n::x)::((moves x).map ((n+1)::·) ++ (moves x).map (n::·))

theorem move_mem : y∈moves x ↔ Step x y := by
  induction x generalizing y with
  | nil =>
    constructor
    · simp [moves]
    · intro e; cases e
  | cons n x ih =>
    cases n with
    | zero =>
      simp only [moves,List.mem_map,ih]
      constructor
      · rintro ⟨z,r,rfl⟩; exact .tail r
      · intro p; cases p with
        | tail r => exact ⟨_,r,rfl⟩
    | succ n =>
      simp only [moves,List.mem_cons,List.mem_append,List.mem_map,ih]
      constructor
      · rintro (rfl|⟨z,t,rfl⟩|⟨z,t,rfl⟩)
        · exact .head
        · exact .tail t
        · exact .both t
      · intro p; cases p with
        | head => exact .inl rfl
        | tail t => exact .inr (.inl ⟨_,t,rfl⟩)
        | both t => exact .inr (.inr ⟨_,t,rfl⟩)

def test (f : List Nat → Nat) (x : List Nat) : Bool :=
  let s := (moves x).map f
  let v := f x
  !s.contains v && (List.range v).all s.contains

variable {f : List Nat → Nat} {D : List Nat → Prop}

theorem verify_table (ok : ∀ z, D z → test f z=true)
    (closed : ∀ z w, D z → Step z w → D w) (h : D x) : g x=f x := by
  induction e : x.sum using Nat.strongRecOn generalizing x with
  | ind a ih =>
    have v := ok x h
    simp only [test, Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      List.contains_iff_mem,List.mem_range] at v
    have mem (k : Nat) : k∈(moves x).map f ↔ offers x k := by
      rw [List.mem_map]
      constructor
      · rintro ⟨y,l,t⟩
        have p := move_mem.mp l
        have d := down p
        exact ⟨y,p,(ih y.sum (by omega) (x:=y) (closed _ _ h p) rfl).trans t⟩
      · rintro ⟨y,p,t⟩
        have d := down p
        exact ⟨y,move_mem.mpr p,(ih y.sum (by omega) (x:=y) (closed _ _ h p) rfl).symm.trans t⟩
    exact Mex.unique (rule x).1 ⟨fun z => Bool.noConfusion (v.1.symm.trans (List.contains_iff_mem.mpr ((mem _).mpr z))),
      fun k t => (mem _).mp (v.2 k t)⟩

end
end PileCodes
