import Letters

/-! Construct t words of length t, with limited pairwise agreement, for every power of two t. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {q t : Nat}

def agree (w : Fin t → Fin t → Fin q) (i j : Fin t) :=
  fun x => w i x=w j x

structure Words (q t : Nat) where
  atRow : Fin t → Fin t → Fin q
  apart : ∀ i j, i.val=0 → j.val=1 → ∀ x, atRow i x≠atRow j x
  bound : ∀ i j, i≠j → q*size (agree atRow i j)≤t

def constants (u : t≤q) : Words q t where
  atRow i _ := ⟨i.val,by omega⟩
  apart i j a b _ h := by have := congrArg Fin.val h; simp only at this; omega
  bound i j n := by
    have z : size (agree (fun i _ => (⟨i.val,by omega⟩ : Fin q)) i j)=0 := by
      apply zero.mpr
      intro _ e
      exact n (Fin.ext (congrArg (@Fin.val q) (show (⟨i.val,by omega⟩ : Fin q)=⟨j.val,by omega⟩ from e)))
    rw [z,Nat.mul_zero]; exact Nat.zero_le _

variable {e : Nat} {mul : Fin (2^e) → Fin (2^e) → Fin (2^e)}

def expand (s : Square mul) (w : Words (2^e) t) (u : 2≤t) : Words (2^e) (2^e*t) := by
  let a := fun i x : Fin (2^e*t) => stamp mul (block i) (w.atRow (row i) (row x)) (block x)
  refine ⟨a,?_,?_⟩
  · intro i j l r x
    have b : block i=block j := by
      apply Fin.ext
      simp only [block,Nat.div_eq_of_lt (show i.val<t by omega),Nat.div_eq_of_lt (show j.val<t by omega)]
    have v := w.apart (row i) (row j)
      (by simp [row,l]) (by simp [row,r,Nat.mod_eq_of_lt (show 1<t by omega)])
    unfold a
    rw [b]
    exact fun eq => v (row x) (same_stamp eq)
  · intro i j n
    by_cases b : block i=block j
    · have z : row i≠row j := fun eq => n (grid _ _ eq b)
      have c : size (agree a i j)≤2^e*size (agree w.atRow (row i) (row j)) := by
        apply fields row block
        · intro x h
          unfold agree a at h
          rw [b] at h
          exact same_stamp h
        · exact fun x y _ _ => grid x y
      exact Nat.mul_le_mul_left _ (Nat.le_trans c (w.bound _ _ z))
    · have c : size (agree a i j)≤t := by
        apply Nat.le_trans _ (Nat.le_of_eq (order_fin t))
        apply map_bound (Q:=fun _ => True) row (fun _ _ => trivial)
        intro x y f g h
        apply grid x y h
        unfold agree a at f g
        rw [←h] at g
        exact distinct_stamp s b f g
      exact Nat.mul_le_mul_left _ c

def makeWords (h : 0<e) (s : Square mul) (n : Nat) : Words (2^e) (2^n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n≤e
    · exact constants (Nat.pow_le_pow_right (by decide) l)
    let c := ih (n-e) (by omega)
    have v : 2≤2^(n-e) := by
      exact Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
    have d : 2^n=2^e*2^(n-e) := by rw [←Nat.pow_add,show e+(n-e)=n by omega]
    rw [d]
    exact expand s c v

def four (n : Nat) : Words 4 (2^n) :=
  makeWords (e:=2) (mul:=table4) (by decide) square4 n

def eight (n : Nat) : Words 8 (2^n) :=
  makeWords (e:=3) (mul:=table8) (by decide) square8 n

end
end StoneValues.Linear
