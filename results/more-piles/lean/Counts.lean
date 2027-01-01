import CapGame

/-! Four counts. O is the number of odd piles, E the number of positive
even piles. U counts odd piles of size at least three and V counts even
piles of size at least four. -/
namespace Caps
set_option maxHeartbeats 1200000

structure Counts where
  o : Nat
  e : Nat
  u : Nat
  v : Nat
  deriving DecidableEq, Repr

def counts : Board → Counts
  | [] => ⟨0,0,0,0⟩
  | n::x =>
    let d := counts x
    if n=0 then d else
    if n=1 then ⟨d.o+1,d.e,d.u,d.v⟩ else
    if n=2 then ⟨d.o,d.e+1,d.u,d.v⟩ else
    if n%2=1 then ⟨d.o+1,d.e,d.u+1,d.v⟩ else ⟨d.o,d.e+1,d.u,d.v+1⟩

def O (x : Board) := (counts x).o
def E (x : Board) := (counts x).e
def U (x : Board) := (counts x).u
def V (x : Board) := (counts x).v
def F (x : Board) := O x+2*E x
def W (x : Board) := F x+U x
def H (x : Board) := W x+U x+V x

def G : Board → Nat
  | [] => 0
  | n::x => min n 4+G x

/-- H and W clip every pile at three and two, respectively. G clips at
four. The third alternative alone covers every board of total ≤ 3k+2. -/
def Zone (k : Nat) (x : Board) : Prop :=
  H x≤3*k+2 ∧ (W x≤2*k+2 ∨ 2*(U x+V x)≤k+1 ∨ G x≤3*k+3)

theorem enter {k : Nat} (hk : 5≤k) {x : Board} (a : W x≤2*k+4) (b : H x≤2*k+6) :
    Zone k x := by
  unfold Zone
  unfold H at *
  omega

theorem cons (n : Nat) (x : Board) :
    (n=0 ∧ O (n::x)=O x ∧ E (n::x)=E x ∧ U (n::x)=U x ∧ V (n::x)=V x) ∨
    (n=1 ∧ O (n::x)=O x+1 ∧ E (n::x)=E x ∧ U (n::x)=U x ∧ V (n::x)=V x) ∨
    (n=2 ∧ O (n::x)=O x ∧ E (n::x)=E x+1 ∧ U (n::x)=U x ∧ V (n::x)=V x) ∨
    (3≤n ∧ n%2=1 ∧ O (n::x)=O x+1 ∧ E (n::x)=E x ∧ U (n::x)=U x+1 ∧ V (n::x)=V x) ∨
    (4≤n ∧ n%2=0 ∧ O (n::x)=O x ∧ E (n::x)=E x+1 ∧ U (n::x)=U x ∧ V (n::x)=V x+1) := by
  unfold O E U V
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ (3≤n ∧ n%2=1) ∨ (4≤n ∧ n%2=0) by omega)
    with rfl|rfl|rfl|a|a
  · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))
  · refine .inr (.inr (.inr (.inl ⟨a.1,a.2,?_⟩)))
    simp [counts,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,a.2]
  · refine .inr (.inr (.inr (.inr ⟨a.1,a.2,?_⟩)))
    simp [counts,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,a.2]

theorem caps (x : Board) :
    U x≤O x ∧ V x≤E x ∧ H x≤x.sum ∧ (O x=0 → E x=0 → x.sum=0) := by
  induction x with
  | nil => decide
  | cons n x ih =>
    have := cons n x
    simp only [List.sum_cons,H,W,F] at *
    omega

theorem clipped (n : Nat) (x : Board) :
    W (n::x)=min n 2+W x ∧ H (n::x)=min n 3+H x := by
  have := cons n x
  unfold H W F;omega

theorem fourth (x : Board) :
    F x+2*(U x+V x)≤G x ∧ H x≤G x ∧ G x≤x.sum := by
  induction x with
  | nil => decide
  | cons n x ih =>
    have q := cons n x
    simp only [F,G,List.sum_cons,H,W] at *
    omega

theorem small_total {k : Nat} {x : Board} (g : x.sum≤3*k+2) : Zone k x := by
  have := fourth x;unfold Zone;omega

theorem Take.more {x y : Board} {j : Nat} (t : Take x y j) :
    G y≤G x ∧ U y+V y≤U x+V x := by
  induction t with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @skip x y t n q ih =>
    have := cons n x;have := cons n y;rw [G,G];omega
  | @hit x y t n q ih =>
    have := cons (n+1) x;have := cons n y;rw [G,G];omega

theorem Take.closed {x y : Board} {j : Nat} (t : Take x y j) :
    W y≤W x ∧ H y≤H x := by
  induction t with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @skip x y t n q ih =>
    have := clipped n x;have := clipped n y;omega
  | @hit x y t n q ih =>
    have := clipped (n+1) x;have := clipped n y;omega

theorem zone_child {k : Nat} {x y : Board} (g : Zone k x) (q : move k x y) : Zone k y := by
  obtain ⟨j,h,_⟩ := q
  have := h.closed;have := h.more
  unfold Zone at *;omega

theorem edge_zone {k : Nat} (hk : 5≤k) (x : Board) (n : Nat) (h : x.sum≤high x+2*k) :
    Zone k (n::x) := by
  have a : W x+high x≤x.sum+2 ∧ H x+high x≤x.sum+3 := by
    clear h; induction x with
    | nil => decide
    | cons i z ih =>
      have := clipped i z; have := caps z
      simp only [List.sum_cons,high,H] at *
      omega
  have := clipped n x
  exact enter hk (by omega) (by omega)

end Caps
