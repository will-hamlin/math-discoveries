import Period
namespace Caps
open Pass Seven.Clock
set_option maxHeartbeats 1500000

theorem perm_size {x y : Board} (h : x.Perm y) :
    x.sum=y.sum ∧ high x=high y := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp only [List.sum_cons,high];omega
  | swap => simp only [List.sum_cons,high];omega
  | trans _ _ f g => exact ⟨f.1.trans g.1,f.2.trans g.2⟩

theorem take_perm {x y : Board} (h : x.Perm y) (z : Board) (j : Nat) (l : Take x z j) :
    ∃ w,Take y w j ∧ z.Perm w := by
  induction h generalizing z j with
  | nil => exact ⟨_,l,.refl _⟩
  | cons a _ ih =>
    cases l with
    | skip _ t =>
      obtain ⟨w,b,u⟩ := ih _ _ t
      exact ⟨_,.skip _ b,.cons _ u⟩
    | hit _ t =>
      obtain ⟨w,b,u⟩ := ih _ _ t
      exact ⟨_,.hit _ b,.cons _ u⟩
  | swap i j x =>
    cases l with
    | skip _ t =>
      cases t with
      | skip _ g => exact ⟨_,.skip _ (.skip _ g),.swap _ _ _⟩
      | hit _ g => exact ⟨_,.hit _ (.skip _ g),.swap _ _ _⟩
    | hit _ t =>
      cases t with
      | skip _ g => exact ⟨_,.skip _ (.hit _ g),.swap _ _ _⟩
      | hit _ g => exact ⟨_,.hit _ (.hit _ g),.swap _ _ _⟩
  | trans _ _ f g =>
    obtain ⟨w,a,b⟩ := f _ _ l
    obtain ⟨u,r,s⟩ := g _ _ a
    exact ⟨u,r,b.trans s⟩

theorem perm {x y : Board} (k : Nat) (h : x.Perm y) : L k x=L k y := by
  induction e : x.sum using Nat.strongRecOn generalizing x y with
  | ind r ih =>
    have half : ∀ a b : Board, a.Perm b → a.sum=r → ∀ t,(∃ z,move k a z ∧ L k z=t) →
        ∃ w,move k b w ∧ L k w=t := by
      intro a b q d t
      rintro ⟨z,⟨j,g,l,u⟩,rfl⟩
      obtain ⟨w,f,p⟩ := take_perm q _ _ g
      have := g.sum
      exact ⟨w,⟨j,f,l,u⟩,(ih z.sum (by omega) p rfl).symm⟩
    have f : (fun t => ∃ z,move k x z ∧ L k z=t)=(fun t => ∃ z,move k y z ∧ L k z=t) := by
      funext t;apply propext
      exact ⟨half x y h e t,half y x h.symm ((perm_size h).1.symm.trans e) t⟩
    have g := law k x;rw [f] at g
    exact rule_eq g (law k y)

def trim (x : Board) := x.filter (fun i => decide (0<i))

theorem trim_size (x : Board) : (trim x).sum=x.sum ∧ high (trim x)=high x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons n x ih =>
    cases n <;> simp [trim,high] at * <;> omega

theorem trim_take {x y : Board} {j : Nat} (t : Take x y j) :
    ∃ z,Take (trim x) z j ∧ trim z=trim y := by
  induction t with
  | nil => exact ⟨_,.nil,rfl⟩
  | skip n _ ih =>
    obtain ⟨w,m,h⟩ := ih
    cases n with
    | zero => exact ⟨w,m,h⟩
    | succ i =>
      refine ⟨_,.skip (i+1) m,?_⟩
      simp [trim] at h ⊢;exact h
  | hit n _ ih =>
    obtain ⟨w,m,h⟩ := ih
    refine ⟨_,.hit n m,?_⟩
    simp only [trim,List.filter_cons] at h ⊢; rw [h]

theorem untrim_take {x y : Board} {j : Nat} (t : Take (trim x) y j) :
    ∃ z,Take x z j ∧ trim z=trim y := by
  induction x generalizing y j with
  | nil => exact ⟨_,t,rfl⟩
  | cons n x ih =>
    cases n with
    | zero =>
      obtain ⟨z,a,b⟩ := ih t
      exact ⟨_,.skip 0 a,b⟩
    | succ i =>
      change Take ((i+1)::trim x) y j at t
      cases t with
      | skip _ q =>
        obtain ⟨z,a,b⟩ := ih q
        refine ⟨_,.skip _ a,?_⟩
        simp only [trim,List.filter_cons] at b ⊢; rw [b]
      | hit _ q =>
        obtain ⟨z,a,b⟩ := ih q
        refine ⟨_,.hit _ a,?_⟩
        simp only [trim,List.filter_cons] at b ⊢; rw [b]

theorem trim_eq {x y : Board} (k : Nat) (h : trim x=trim y) : L k x=L k y := by
  induction e : x.sum using Nat.strongRecOn generalizing x y with
  | ind r ih =>
    have half : ∀ a b : Board, trim a=trim b → a.sum=r → ∀ t,(∃ z,move k a z ∧ L k z=t) →
        ∃ w,move k b w ∧ L k w=t := by
      intro a b q d t
      rintro ⟨z,⟨j,g,l,u⟩,rfl⟩
      obtain ⟨w,f,p⟩ := trim_take g
      rw [q] at f
      obtain ⟨v,s,c⟩ := untrim_take f
      have := g.sum
      exact ⟨v,⟨j,s,l,u⟩,(ih z.sum (by omega) (c.trans p).symm rfl).symm⟩
    have a : y.sum=r := by rw [← (trim_size y).1,← h,(trim_size x).1,e]
    have f : (fun t => ∃ z,move k x z ∧ L k z=t)=(fun t => ∃ z,move k y z ∧ L k z=t) := by
      funext t;apply propext
      exact ⟨half x y h e t,half y x h.symm a t⟩
    have g := law k x;rw [f] at g
    exact rule_eq g (law k y)

def insertSize (n : Nat) : Board → Board
  | [] => [n]
  | i::x => if n≤i then n::i::x else i::insertSize n x

theorem insert_perm (n : Nat) (x : Board) : (insertSize n x).Perm (n::x) := by
  induction x with
  | nil => exact .refl _
  | cons i x ih =>
    rw [insertSize];split
    · exact .refl _
    · exact (List.Perm.cons i ih).trans (.swap _ _ _)

def canon : Board → Board
  | [] => []
  | n::x => if n=0 then canon x else insertSize n (canon x)

theorem canon_perm (x : Board) : (canon x).Perm (trim x) := by
  induction x with
  | nil => exact .refl _
  | cons i x ih =>
    cases i with
    | zero => exact ih
    | succ i => exact (insert_perm _ _).trans (.cons _ ih)

theorem canon_eq (k : Nat) (x : Board) (p q : Nat) :
    L k (p::q::canon x)=L k (p::q::x) := by
  have t : (canon x).Perm (trim x) := canon_perm _
  rw [perm k (List.Perm.cons p (.cons q t))]
  apply trim_eq
  simp [trim,List.filter_cons,List.filter_filter]

theorem canon_size (x : Board) :
    (canon x).sum=x.sum ∧ high (canon x)=high x := by
  have t : (canon x).Perm (trim x) := canon_perm _
  exact ⟨(perm_size t).1.trans (trim_size x).1,(perm_size t).2.trans (trim_size x).2⟩

end Caps
