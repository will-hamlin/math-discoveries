import Arrange
namespace Caps.Check
open Seven.Clock
set_option maxHeartbeats 2000000

abbrev Child := Board × Nat
abbrev State := Board × Nat × Nat

def raw : Board → List Child
  | [] => [([],0)]
  | n::x =>
    let r := raw x
    r.map (fun z => (n::z.1,z.2)) ++
      if n=0 then [] else r.map (fun z => ((n-1)::z.1,z.2+1))

theorem raw_iff (x y : Board) (j : Nat) : (y,j) ∈ raw x ↔ Take x y j := by
  induction x generalizing y j with
  | nil =>
    simp only [raw,List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩;exact .nil
    · intro m;cases m;exact ⟨rfl,rfl⟩
  | cons i x ih =>
    simp only [raw,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨⟨z,t⟩,q,f⟩|q)
      · simp only [Prod.mk.injEq] at f
        obtain ⟨rfl,rfl⟩ := f
        exact .skip _ ((ih _ _).mp q)
      · cases i with
        | zero => simp at q
        | succ i =>
          simp only [Nat.succ_ne_zero,if_false,List.mem_map] at q
          obtain ⟨⟨z,t⟩,u,f⟩ := q
          simp only [Prod.mk.injEq] at f
          obtain ⟨rfl,rfl⟩ := f
          exact .hit _ ((ih _ _).mp u)
    · intro q
      cases q with
      | skip _ h => exact .inl ⟨_,(ih _ _).mpr h,rfl⟩
      | hit _ h =>
        right
        simp only [Nat.succ_ne_zero,if_false,List.mem_map]
        exact ⟨_,(ih _ _).mpr h,rfl⟩

def choices (x : Board) : List Child :=
  ((raw x).map (fun z => (canon z.1,z.2))).eraseDups

theorem allowed {x z : Board} {j : Nat} :
    (z,j) ∈ choices x ↔ ∃ y, Take x y j ∧ canon y=z := by
  simp only [choices,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨⟨y,t⟩,h,s⟩
    simp only [Prod.mk.injEq] at s
    exact ⟨y,by rw [← s.2];exact (raw_iff _ _ _).mp h,s.1⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨(y,j),(raw_iff _ _ _).mpr h,rfl⟩

def costs : Nat → List Nat
  | 0 => [0]
  | _+1 => [0,1]

theorem cost_iff (i a : Nat) : a ∈ costs i ↔ a≤1 ∧ a≤i := by
  cases i <;> simp [costs] <;> omega

def children (k : Nat) (x : Board) (p q : Nat) : List State :=
  (costs p).flatMap fun a =>
    (costs q).flatMap fun b =>
      ((choices x).filter (fun z => decide (1≤a+b+z.2 ∧ a+b+z.2≤k))).map
        (fun z => (z.1,p-a,q-b))

theorem child_iff {k : Nat} {x : Board} {p q : Nat} {z : State} :
    z ∈ children k x p q ↔ ∃ y t a b, Take x y t ∧ a≤1 ∧ a≤p ∧ b≤1 ∧ b≤q ∧
      1≤a+b+t ∧ a+b+t≤k ∧ (canon y,p-a,q-b)=z := by
  simp only [children,List.mem_flatMap,cost_iff,List.mem_map,List.mem_filter,decide_eq_true_iff]
  constructor
  · rintro ⟨a,⟨l,u⟩,b,⟨r,v⟩,⟨w,t⟩,⟨e,i,j⟩,h⟩
    obtain ⟨y,f,rfl⟩ := allowed.mp e
    exact ⟨y,t,a,b,f,l,u,r,v,i,j,h⟩
  · rintro ⟨y,t,a,b,f,l,u,r,v,i,j,rfl⟩
    exact ⟨a,⟨l,u⟩,b,⟨r,v⟩,(canon y,t),⟨allowed.mpr ⟨y,f,rfl⟩,i,j⟩,rfl⟩

theorem prepend {x y : Board} {j : Nat} (t : Take x y j) {p a : Nat}
    (l : a≤1) (u : a≤p) : Take (p::x) ((p-a)::y) (a+j) := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · simp; exact .skip _ t
  obtain ⟨m,rfl⟩ : ∃ m,p=m+1 := ⟨p-1,by omega⟩
  rw [Nat.add_comm 1];exact .hit _ t

noncomputable def valueAt (k : Nat) (z : State) := L k (z.2.1::z.2.2::z.1)

theorem moves (k : Nat) (x : Board) (p q : Nat) :
    Rule (fun j => ∃ z ∈ children k x p q,valueAt k z=j) (L k (p::q::x)) := by
  have eq : (fun j => ∃ z ∈ children k x p q,valueAt k z=j)=
      (fun j => ∃ y,move k (p::q::x) y ∧ L k y=j) := by
    funext j;apply propext
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨y,t,a,b,f,l,u,r,v,i,j,rfl⟩ := child_iff.mp h
      exact ⟨_,⟨_,prepend (prepend f r v) l u,by omega,by omega⟩,(canon_eq _ _ _ _).symm⟩
    · rintro ⟨y,⟨t,h,l,u⟩,rfl⟩
      cases h with
      | skip _ r =>
        cases r with
        | skip _ g => exact ⟨_,child_iff.mpr ⟨_,_,0,0,g,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩,canon_eq _ _ _ _⟩
        | hit _ g => exact ⟨_,child_iff.mpr ⟨_,_,0,1,g,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩,canon_eq _ _ _ _⟩
      | hit _ r =>
        cases r with
        | skip _ g => exact ⟨_,child_iff.mpr ⟨_,_,1,0,g,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩,canon_eq _ _ _ _⟩
        | hit _ g => exact ⟨_,child_iff.mpr ⟨_,_,1,1,g,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩,canon_eq _ _ _ _⟩
  rw [eq];exact law k _

end Caps.Check
