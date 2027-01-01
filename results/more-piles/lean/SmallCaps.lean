import Checked
import Edges
import Independent
namespace Caps.Check
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

theorem base_shift {k : Nat} (hk : k=3 ∨ k=4) (cert : Certificate k)
    (x : Board) (p : Nat) (s : x.sum≤2*k) (hp : p≤5) : Shift k x p 3 := by
  have h := covered hk x (.inl s)
  have a := (edge_rule hk _ _ h hp).1 (by rw [(canon_size x).1];exact s)
  unfold Shift
  rw [← canon_eq k x p 5,← canon_eq k x p 3,checked hk cert _ _ _ h hp (by decide),
    checked hk cert _ _ _ h hp (by decide)]
  exact a

theorem peel (x : Board) :
    ∃ w : Board,high w≤high x ∧ high x+w.sum=x.sum ∧
      ∀ k n : Nat,L k (n::x)=L k (high x::n::w) := by
  have a : high x ∈ 0::x := by
    induction x with
    | nil => exact .head _
    | cons i x ih =>
      rw [high]
      by_cases t : high x≤i
      · rw [Nat.max_eq_left t];simp
      · rw [Nat.max_eq_right (by omega : i≤high x)]
        simp only [List.mem_cons] at *
        rcases ih with v|v
        · exact .inl v
        · exact .inr (.inr v)
  let w := (0::x).erase (high x)
  have p : (0::x).Perm (high x::w) := List.perm_cons_erase a
  have b := perm_size p
  simp only [List.sum_cons,high] at b
  refine ⟨w,by omega,by omega,?_⟩
  intro k n
  have g : L k (n::x)=L k (n::0::x) := by
    apply trim_eq
    simp [trim,List.filter_cons]
  exact g.trans (perm k ((List.Perm.cons n p).trans (.swap _ _ _)))

theorem box {k : Nat} (hk : k=3 ∨ k=4) (cert : Certificate k)
    (x : Board) (n : Nat) (h : high x≤n) (l : n≤2) (m : x.sum≤n+2*k)
    (e : n≤1 → x.sum+1≤n+2*k) :
    L k ((n+2)::x)=L k (n::x)+2 ∧ (n=2 → L k ((n+3)::x)=L k ((n+1)::x)+2) := by
  obtain ⟨w,a,b,d⟩ := peel x
  have v : Small k w := by
    by_cases u : high x=0
    · have := no_piles (show high w=0 by omega);left;omega
    · unfold Small;omega
  have f := covered hk w v
  have g := canon_size w
  have j := edge_rule hk _ (high x) f (by omega)
  have t (q : Nat) (hq : q≤5) : L k (q::x)=cell k (canon w) (high x) q :=
    (d k q).trans ((canon_eq _ _ _ _).symm.trans (checked hk cert _ _ _ f (by omega) hq))
  rw [t (n+2) (by omega),t n (by omega),t (n+3) (by omega),t (n+1) (by omega)]
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  · exact ⟨j.2.2.2 (by omega) (by omega),by omega⟩
  · exact ⟨j.2.2.1 (by omega) (by omega) (by omega),by omega⟩
  · have u := j.2.1 (by omega) (by omega) (by omega)
    exact ⟨u.1,fun _ => u.2⟩

theorem small_base {k : Nat} (hk : k=3 ∨ k=4) (cert : Certificate k) : Boundary k := by
  constructor
  · intro x n h l m
    exact (box hk cert x n h (by omega) (by omega) (by omega)).1
  · intro x n h l m r
    by_cases t : n=2
    · have q := box hk cert x n h (by omega) m (by omega)
      exact ⟨q.1,q.2 t⟩
    obtain ⟨w,a,b,d⟩ := peel x
    rw [d k (n+2),d k n,d k (n+3),d k (n+1)]
    exact ⟨two_free (by omega) (base_shift hk cert) w _ n (by omega) (by omega),
           two_free (by omega) (base_shift hk cert) w _ (n+1) (by omega) (by omega)⟩

theorem small_sharp {k : Nat} (hk : k=3 ∨ k=4) (cert : Certificate k) : Witness k := by
  let w := List.replicate (2*k) 1
  have p : w∈rows k ∧ cell k w 1 1=4 ∧ cell k w 3 1=5 := by
    unfold w
    rcases hk with rfl|rfl <;> decide +kernel
  unfold Witness
  rw [List.replicate_succ]
  exact ⟨(checked hk cert w 1 1 p.1 (by decide) (by decide)).trans p.2.1,
    (checked hk cert w 3 1 p.1 (by decide) (by decide)).trans p.2.2⟩

end Caps.Check
