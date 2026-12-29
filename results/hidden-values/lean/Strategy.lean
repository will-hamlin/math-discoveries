import CoinPile
import Parity

/-! Every winning move with a pile of r coins, for any initial count of free dots. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section

variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}


theorem no_change (m : E.Move p q) (u : sub (fresh p q) (E.Free p)) :
    steps E p r=steps E q r ∧ size (E.Free p)=size (E.Free q)+size (fresh p q) := by
  have none : size (gains E p q)=0 :=
    zero.mpr (fun y t => (active m).mpr ⟨y,t⟩ u)
  have t := count_step m (r:=r) (by omega)
  constructor
  · unfold steps; rw [t,none,Nat.add_zero]
  · apply add (fun _ h v => h.1.1 v.1)
    intro y
    constructor
    · intro f
      by_cases a : q y
      · exact .inr ⟨a,f.1.1⟩
      · exact .inl (keep m.1 f a)
    · rintro (f|b)
      · refine ⟨after_free m u f.1,fun z e h => ?_⟩
        by_cases l : E.Hidden q z
        · exact f.2 z e l
        · exact (zero.mp none z ⟨h,l⟩).elim
      · exact u y b

theorem active_reply (a : Grouped E p r) (m : E.Move p q)
    (u : ¬sub (fresh p q) (E.Free p)) : E.score q=r ↔
    steps E p r%2=1 ∧ ∃ x, Key E p r x ∧ q=sweep E p x := by
  constructor
  · intro v
    have l := fresh_bound a m u
    have t : Small E p q r := ⟨m,by omega,by omega⟩
    have e := (parity (persist a m)).mp v
    have d := fewer a m t.2.1
    exact ⟨by omega,forced_sweep a t⟩
  · rintro ⟨e,x,k,rfl⟩
    have t := sweep_small a k
    have d := fewer a m t.2.1
    exact (parity (persist a m)).mpr ⟨t.2.2,by omega⟩

theorem coin_reply (a : Grouped E p r) (n : Nat) :
    n<r ∧ E.score p=n ↔ n<r ∧ size (E.Free p)=n := by
  by_cases h : size (E.Free p)<r
  · rw [below a h]
  have := free_bound E p
  omega

theorem classify (a : Grouped E p r) (q : SetOf V) (n : Nat) :
    Wins E p r q n ↔
    (q=p ∧ n<r ∧ size (E.Free p)=n) ∨
    (n=r ∧ steps E p r%2=0 ∧ E.Move p q ∧ sub (fresh p q) (E.Free p) ∧ size (E.Free q)=r) ∨
    (n=r ∧ steps E p r%2=1 ∧ ∃ x, Key E p r x ∧ q=sweep E p x) := by
  unfold Wins
  rw [same_value]
  constructor
  · rintro ⟨(⟨m,rfl⟩|⟨rfl,u⟩),e⟩
    · by_cases z : sub (fresh p q) (E.Free p)
      · have v := (parity (persist a m)).mp e
        exact .inr (.inl ⟨rfl,by rw [(no_change (r:=n) m z).1]; exact v.2,m,z,v.1⟩)
      · exact .inr (.inr ⟨rfl,(active_reply a m z).mp e⟩)
    · exact .inl ⟨rfl,(coin_reply a _).mp ⟨u,e⟩⟩
  · rintro (⟨rfl,u,e⟩|⟨rfl,v,m,z,g⟩|⟨rfl,v,x,k,rfl⟩)
    · exact ⟨.inr ⟨rfl,u⟩,((coin_reply a _).mpr ⟨u,e⟩).2⟩
    · exact ⟨.inl ⟨m,rfl⟩,(parity (persist a m)).mpr
        ⟨g,by rw [←(no_change m z).1]; assumption⟩⟩
    · have t := sweep_small a k
      have d := fewer a t.1 t.2.1
      exact ⟨.inl ⟨t.1,rfl⟩,(parity (persist a t.1)).mpr ⟨t.2.2,by omega⟩⟩

theorem tied_supply (a : Grouped E p r) (h : size (E.Free p)=r) (q : SetOf V) (n : Nat) :
    Wins E p r q n ↔ n=r ∧ steps E p r%2=1 ∧ ∃ x, Key E p r x ∧ q=sweep E p x := by
  rw [classify a]
  constructor
  · rintro (⟨_,u,e⟩|⟨_,_,m,z,g⟩|b)
    · omega
    · obtain ⟨y,t⟩ := step_exists m
      have u : 0<size (fresh p q) := pos.mpr ⟨y,t⟩
      have w := (no_change (r:=r) m z).2
      omega
    · exact b
  · exact fun b => .inr (.inr b)

theorem distinct_moves (v : Key E p r x) (w : Key E p r y) :
    sweep E p x=sweep E p y ↔ opens E p x=opens E p y := by
  constructor
  · intro e
    rw [←hit v.1,e,hit w.1]
  · intro e; unfold sweep; rw [e]

end
end StoneValues.HiddenGame
