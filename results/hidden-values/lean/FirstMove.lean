import Suffix

/-! Every winning move in the deck with or without any single extra letter. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section

open Dot
variable {m t j : Nat}

/-- The first numbered card and the blank, on the board after the first move. -/
def answer (m : Nat) : SetOf (Dot m)
  | .start | .plain => True
  | .card i => i.val=0
  | .bonus _ => False

theorem first_named (v : 0<cut m t j) (i : Fin m) (b : i.val=0) (x : Fin m) :
    names t j i x ↔ x=i := by
  unfold names cut at *
  split at v <;> omega

theorem small_key (v : 0<cut m t j) (i : Fin m) (b : i.val=0) :
    Key (deck m t j) (initial m) 1 (.card i) := by
  refine ⟨(ready _ _ _ _).mpr (.inr ⟨_,rfl⟩),?_⟩
  have e : opens (deck m t j) (initial m) (.card i)=single (.bonus i) := by
    funext z; apply propext
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (hidden _ _ _ _).mp h.1
      exact congrArg bonus ((first_named v i b x).mp h.2)
    · rintro (rfl : z=.bonus i)
      exact (exposed _ _).mpr (Or.inl rfl)
  rw [e]; exact unit _

theorem only_key {z : Dot m} (a : Key (deck m t j) (initial m) 1 z) :
    ∃ i, z=.card i ∧ i.val=0 := by
  rcases (ready _ _ _ _).mp a.1 with rfl|⟨i,rfl⟩
  · have e : size (opens (deck m t j) (initial m) .plain)=0 :=
      zero.mpr (fun y v => (plain_free _ _ _).2 _ v.2 v.1)
    have := a.2; omega
  · refine ⟨i,rfl,?_⟩
    apply byContradiction; intro u
    let k : Fin m := ⟨i.val-1,by omega⟩
    have x : opens (deck m t j) (initial m) (.card i) (.bonus i) :=
      (exposed _ _).mpr (Or.inl rfl)
    have y : opens (deck m t j) (initial m) (.card i) (.bonus k) :=
      (exposed _ _).mpr (Or.inr (.inl (by dsimp [k]; omega)))
    have e := two x y (by
      intro z
      have r := congrArg Fin.val (Dot.bonus.inj z)
      dsimp [k] at r; omega)
    exact Nat.ne_of_gt e a.2

theorem exact_sweep (v : 0<cut m t j) (i : Fin m) (b : i.val=0) :
    sweep (deck m t j) (initial m) (.card i)=answer m := by
  funext z; apply propext
  constructor
  · rintro (h|⟨k,u⟩)
    · change z=.start at h; subst z; trivial
    rcases (ready _ _ _ _).mp k with rfl|⟨l,rfl⟩
    · trivial
    have o := u (.bonus l) ((exposed _ _).mpr (Or.inl rfl))
    have e := (first_named v i b l).mp o.2
    exact (congrArg Fin.val e).trans b
  · intro h
    cases z with
    | start => exact .inl rfl
    | plain =>
      exact .inr ⟨(plain_free _ _ _).1,fun y a => ((plain_free _ _ _).2 y a.2 a.1).elim⟩
    | card l =>
      change l.val=0 at h
      have e : l=i := Fin.ext (h.trans b.symm)
      subst l
      exact .inr ⟨(small_key v i b).1,fun _ e => e⟩
    | bonus => exact h.elim

theorem winning (q : SetOf (Dot m)) (n : Nat) :
    Wins (deck m t j) (initial m) 1 q n ↔ cut m t j%2=1 ∧ q=answer m ∧ n=1 := by
  rw [tied_supply (singles (separate _ _ _)) (free _ _ _)]
  simp only [steps,released,Nat.div_one]
  constructor
  · rintro ⟨e,h,z,k,rfl⟩
    obtain ⟨i,rfl,b⟩ := only_key k
    exact ⟨h,exact_sweep (by omega) i b,e⟩
  · rintro ⟨v,e,rfl⟩
    have a := within m t j
    let i : Fin m := ⟨0,by omega⟩
    exact ⟨rfl,v,.card i,small_key (by omega) i rfl,e.trans (exact_sweep (by omega) i rfl).symm⟩

theorem puzzle (q : SetOf (Dot 9)) (n : Nat) :
    Wins (deck 9 9 0) (initial 9) 1 q n ↔ q=answer 9 ∧ n=1 := by
  rw [winning]; simp [cut]

theorem extra_H : lost (deck 9 6 7) (initial 9) 1 := (outcome _ _ _).mpr rfl

end
end StoneValues.HiddenGame.Desk
