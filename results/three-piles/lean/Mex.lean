import Labels
import Reduce

/-! The formula is the unique nimber assignment for the actual three-pile moves. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

theorem shifts_iff (p q r : Nat) :
    (p,q,r) ∈ shifts ↔ p≤1 ∧ q≤1 ∧ r≤1 ∧ 0<p+q+r := by
  simp [shifts]
  omega

theorem list_exact (ab : a≤b) (bc : b≤c) (s : i<8) :
    i ∈ options a b c ↔ offers a b c i := by
  constructor
  · intro t
    obtain ⟨⟨p,q,r⟩,m,g⟩ := List.mem_map.mp t
    change entry a b c p q r=i at g
    have h := (shifts_iff p q r).mp m
    unfold entry at g
    split at g
    next u =>
      unfold allowed at u
      exact ⟨a-p,b-q,c-r,by unfold Step; omega,(sorted u.2.2.2.1 u.2.2.2.2).trans g⟩
    next => omega
  · rintro ⟨x,y,z,m,v⟩
    have d := sorted_move m
    have e : Low a b c=a := by unfold Low; omega
    have f : Mid a b c=b := by unfold Mid; omega
    have l : High a b c=c := by unfold High; omega
    rw [e,f,l] at d
    have w := order x y z
    unfold label at v
    generalize Low x y z=X at d w v
    generalize Mid x y z=Y at d w v
    generalize High x y z=Z at d w v
    unfold Step at d
    refine List.mem_map.mpr ⟨(a-X,b-Y,c-Z),(shifts_iff ..).mpr (by omega),?_⟩
    change entry a b c (a-X) (b-Y) (c-Z)=i
    rw [entry,if_pos (by unfold allowed; omega),
        show a-(a-X)=X by omega,show b-(b-Y)=Y by omega,show c-(c-Z)=Z by omega]
    exact v

def IsSG (f : Nat → Nat → Nat → Nat) :=
  ∀ a b c,
    (∀ x y z, Step a b c x y z → f x y z ≠ f a b c) ∧
    (∀ i, i<f a b c → ∃ x y z, Step a b c x y z ∧ f x y z=i)

theorem local_mex (ab : a≤b) (bc : b≤c) :
    ¬offers a b c (value a b c) ∧ (∀ i, i<value a b c → offers a b c i) := by
  have m := local_rule ab bc
  simp [check] at m
  have bnd := small_value a b c
  constructor
  · intro n
    exact m.1 ((list_exact ab bc bnd).mpr n)
  · intro i p
    exact (list_exact ab bc (by omega)).mp (m.2 i p)

theorem correct : IsSG label := by
  intro a b c
  have w := order a b c
  have m := local_mex w.1 w.2
  constructor
  · intro x y z p h
    exact m.1 (offer_sort.mpr ⟨_,_,_,p,h⟩)
  · intro i p
    exact offer_sort.mp (m.2 i p)

theorem unique (f : Nat → Nat → Nat → Nat) (s : IsSG f) : f=label := by
  funext a b c
  induction eq : a+b+c using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
    have v {x y z} (m : Step a b c x y z) : f x y z=label x y z := by
      exact ih _ (Nat.lt_of_lt_of_eq m.2.2.2.2.2.2 eq) x y z rfl
    by_cases l : f a b c<label a b c
    · obtain ⟨x,y,z,m,h⟩ := (correct a b c).2 _ l
      exact False.elim ((s a b c).1 _ _ _ m ((v m).trans h))
    by_cases r : label a b c<f a b c
    · obtain ⟨x,y,z,m,h⟩ := (s a b c).2 _ r
      exact False.elim ((correct a b c).1 _ _ _ m ((v m).symm.trans h))
    omega

end ThreePiles
