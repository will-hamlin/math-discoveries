import Std

/-! Count distinguishable subsets by their Boolean incidence lists. -/
namespace Spokes

def removed : List Bool → Nat
  | [] => 0
  | false::bs => removed bs
  | true::bs => removed bs + 1

theorem removed_le (bs : List Bool) : removed bs≤bs.length := by
  induction bs with
  | nil => simp [removed]
  | cons a l ih => cases a <;> simp [removed] <;> omega

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, d+1 => choose n (d+1) + choose n d

def labels : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (labels n 0).map (false :: ·)
  | n+1, d+1 => (labels n (d+1)).map (false :: ·) ++
    (labels n d).map (true :: ·)

theorem what (s d : Nat) (bs : List Bool) :
    bs ∈ labels s d ↔ bs.length=s ∧ removed bs=d := by
  induction s generalizing d bs with
  | zero =>
    cases d <;> cases bs <;> simp [labels,removed]
  | succ n ih =>
    cases d <;> cases bs with
    | nil => simp [labels]
    | cons b bs =>
      cases b <;> simp [labels,List.mem_map,ih,removed] <;> omega

theorem how_many (s d : Nat) : (labels s d).length=choose s d := by
  induction s generalizing d with
  | zero => cases d <;> rfl
  | succ n ih =>
    have e : choose n 0=1 := by cases n <;> rfl
    cases d <;> simp [labels,choose,ih,e]

theorem distinct_map {α β : Type} (f : α → β) (injective : ∀ a b, f a=f b → a=b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne eq => ne (injective a b eq)) h

theorem distinct_labels (s d : Nat) : (labels s d).Nodup := by
  induction s generalizing d with
  | zero => cases d <;> simp [labels]
  | succ n ih =>
    have u (b : Bool) (k : Nat) := distinct_map (fun bs : List Bool => b::bs)
      (by simp) (ih k)
    cases d with
    | zero => exact u _ _
    | succ d =>
      rw [labels,List.nodup_append]
      refine ⟨u _ _,u _ _,?_⟩
      intro x a y b
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      simp

theorem one (s : Nat) : choose s 1=s := by
  induction s with
  | zero => rfl
  | succ n ih =>
    have e : choose n 0=1 := by cases n <;> rfl
    rw [choose,e,ih]

theorem positive {s d : Nat} (h : d≤s) : 0<choose s d := by
  induction s generalizing d with
  | zero => rw [show d=0 by omega]; decide
  | succ n ih =>
    cases d with
    | zero => exact Nat.zero_lt_one
    | succ d => rw [choose]; have := ih (d:=d) (by omega); omega

theorem more {s d : Nat} (h : 0<d) (l : d<s) : 2≤choose s d := by
  cases s with
  | zero => omega
  | succ n =>
    cases d with
    | zero => omega
    | succ d =>
      rw [choose]
      have := positive (s:=n) (d:=d+1) (by omega)
      have := positive (s:=n) (d:=d) (by omega)
      omega

end Spokes
