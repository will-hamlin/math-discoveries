import Distinct
import Reach
namespace PairGame
set_option maxHeartbeats 2500000

/-- The defining mex property of the Sprague-Grundy function. -/
def IsGrundy (a B : Nat) (f : Board → Nat) : Prop :=
  (∀ x y, Move a B x y → f x≠f y) ∧
    ∀ x j,j<f x → ∃ y,Move a B x y ∧ f y=j

theorem formula {a B : Nat} (h : Valid a B) : IsGrundy a B (G a B) := by
  constructor
  · intro x y m
    rw [(split_at h x).score h,(split_at h y).score h]
    exact distinct h m (split_at h x) (split_at h y)
  · intro x j l
    rw [(split_at h x).score h] at l
    exact reach h (split_at h x) l

theorem unique {a B : Nat} (h : Valid a B) (f : Board → Nat) (p : IsGrundy a B f) :
    f=G a B := by
  funext x
  have g := formula h
  induction e : total x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rcases Nat.lt_trichotomy (f x) (G a B x) with l|l|l
    · obtain ⟨y,m,v⟩ := g.2 x _ l
      exact False.elim (p.1 _ _ m (by rw [ih _ (e ▸ m.2.2.2.1) y rfl,v]))
    · exact l
    · obtain ⟨y,m,v⟩ := p.2 x _ l
      rw [ih _ (e ▸ m.2.2.2.1) y rfl] at v
      exact False.elim (g.1 _ _ m v.symm)

def add (a B : Nat) (x : Board) : Board := (x.1+a,x.2+B)

theorem shift {a B : Nat} (h : Valid a B) (x : Board) :
    G a B (add a B x)=G a B x := by
  let q := blocks a B x
  let t := total x-q*(a+B)
  let v := x.2-q*B
  have s : Split a B x q t v := split_at h x
  have r : Split a B (add a B x) (q+1) t v := by
    have w : total (add a B x)=total x+a+B := by unfold total add;simp;omega
    exact ⟨by have := s.size;rw [Nat.succ_mul];omega,
       by have := s.blue;rw [Nat.succ_mul];simp only [add];omega,s.bound⟩
  exact (r.score h).trans (s.score h).symm

theorem upper {a B : Nat} (h : Valid a B) (x : Board) :
    G a B x<(a+1)*B := by
  have f (t v : Nat) (s : t<a+B ∨ v<B) : base a t v<(a+1)*B := by
    have g := bounded a t v
    rcases s with u|u
    · have k := Nat.mul_le_mul_left a (show 1≤B from h.extra)
      rw [Nat.add_mul];omega
    · have := Nat.mul_le_mul_left (a+1) (show v+1≤B by omega)
      omega
  rw [(split_at h x).score h]
  exact f _ _ (split_at h x).bound

theorem maximal {a B : Nat} (h : Valid a B) :
    G a B (a*B,B-1)+1=(a+1)*B := by
  have r := h.extra
  let t := a*B+(B-1)
  have s : Split a B (a*B,B-1) 0 t (B-1) := by
    refine ⟨by simp [total,t],by simp,.inr (by omega)⟩
  have e : t=a+(a+1)*(B-1) := by
    have w := Nat.mul_succ (a+1) (B-1)
    rw [show (B-1).succ=B by omega,Nat.add_mul a 1 B] at w
    unfold t;omega
  have m : t%(a+1)=a := by
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [s.score h,base,m,Nat.add_mul a 1 B]
  unfold t at *;omega

end PairGame
