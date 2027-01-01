import Diagonal
import Permute
namespace Pass.Nim
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def Test (m n a b c d : Nat) : Prop :=
  (2≤n → better c d=better a b+2 ∧ d=b+2) ∧ (m≤n+3 → c=a+2)
instance (m n a b c d : Nat) : Decidable (Test m n a b c d) := by
  unfold Test;infer_instance

def boundary (x : Piles) (n : Nat) :=
  Test (mass x) n (D x n) (D x (n+1)) (D x (n+2)) (D x (n+3))

theorem finite_check : rows.all (fun x => (List.range 6).all (fun p =>
    (List.range 6).all (fun n => decide
    (p≤n → peak x≤n → p+mass x≤n+4 →
      Test (p+mass x) n (tab x p n) (tab x p (n+1)) (tab x p (n+2)) (tab x p (n+3))))))=true := by
  decide +kernel

theorem box (x : Piles) (p n : Nat) (h : x∈rows) (l : p≤n)
    (r : peak x≤n) (m : p+mass x≤n+4) (b : n≤5) : boundary (pile p x) n := by
  have w := List.all_eq_true.mp finite_check x h
  have u := List.all_eq_true.mp w p (List.mem_range.mpr (by omega))
  have t := of_decide_eq_true (List.all_eq_true.mp u n (List.mem_range.mpr (by omega))) l r m
  have f (i : Nat) (a : i≤11) : D (pile p x) i=tab x p i := checked x p i h (by omega) a
  unfold boundary
  rw [mass_pile,f n (by omega),f (n+1) (by omega),f (n+2) (by omega),f (n+3) (by omega)]
  exact t

theorem peak_le (x : Piles) : peak x≤mass x := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons i x ih => simp only [mass,peak];omega

theorem grow_test {m n a b c d : Nat} (t : Test m n a b c d) (k : 2≤n) :
    Test (m+2) (n+2) (a+4) (b+4) (c+4) (d+4) := by
  obtain ⟨f,g⟩ := t
  obtain ⟨u,v⟩ := f k
  constructor
  · intro _
    have e (i j : Nat) : better (i+4) (j+4)=better i j+4 := by
      change better (i+2+2) (j+2+2)=better i j+2+2
      rw [same_plus,same_plus]
    rw [e,e,u,v]; omega
  · intro q; have := g (by omega); omega

theorem equal_top (x : Piles) (n : Nat) (m : mass x≤4) (h : peak x≤n) :
    boundary (pile n x) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n≤5
    · exact box x n n (small m) (Nat.le_refl _) h (by omega) z
    obtain ⟨r,rfl⟩ : ∃ r,n=r+2 := ⟨n-2,by omega⟩
    have k : 4≤r := by omega
    have t := ih r (by omega) (by have := peak_le x; omega)
    unfold boundary at t ⊢
    have e (i : Nat) : D (pile (r+2) x) (r+2+i)=D (pile r x) (r+i)+4 := by
      rw [Nat.add_right_comm]
      exact diagonal x m r (r+i) k (by omega)
    have a : D (pile (r+2) x) (r+2)=D (pile r x) r+4 := e 0
    rw [a,e 1,e 2,e 3,show mass (pile (r+2) x)=mass (pile r x)+2 by
      rw [mass_pile,mass_pile];omega]
    exact grow_test t (by omega)

theorem thin (x : Piles) (h : peak x≤1) (l : mass x≤5) : x ∈ rows := by
  have eq (w : Piles) (hw : peak w≤1) : w=List.replicate (mass w) 0 := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [peak] at hw
      have e : i=0 := by omega
      subst i
      rw [mass,show 0+1+mass w=mass w+1 by omega,List.replicate_succ]
      exact congrArg _ (ih (by omega))
  by_cases m : mass x≤4
  · exact small m
  rw [eq x h,show mass x=5 by omega];decide

theorem border (x : Piles) (n : Nat) (h : peak x≤n) (m : mass x≤n+4)
    (e : peak x=n ∨ n≤2) : boundary x n := by
  by_cases u : 0<peak x
  · obtain ⟨w,k,f⟩ := largest u
    have g := (size_perm k).2
    rw [peak_pile] at g
    have z : boundary (pile (peak x) w) n := by
      rcases e with e|e
      · rw [e]; exact equal_top w n (by omega) (by omega)
      · have r : w ∈ rows := by
          by_cases a : mass w≤4
          · exact small a
          · exact thin w (by omega) (by omega)
        exact box w _ n r h (by omega) (by omega) (by omega)
    unfold boundary at z ⊢
    rw [(size_perm k).1,perm k n,perm k (n+1),perm k (n+2),perm k (n+3)]
    exact z
  cases x with
  | nil =>
    have a : ¬nim.active [] := nim.dead [] rfl
    have b (i : Nat) : D [] i=i := nim.still [] a i
    unfold boundary Test
    rw [b,b,b,b]
    exact ⟨fun _ => ⟨same_plus n (n+1),rfl⟩,fun _ => rfl⟩
  | cons i w => simp only [peak] at u;omega

end Pass.Nim
