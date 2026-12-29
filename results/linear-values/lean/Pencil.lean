import Tables
import Spare

/-! The value for every extra edge and the best answers to all nine openings. -/
namespace StoneValues.Linear.Coins
open Classical Graph
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 4096

theorem starts :
    ∀ e : Added, (∀ i : Dot, get e (first i)≠get e 0) ∧
    ∀ z : Fin 8, z.val<get e 0 → ∃ i : Dot, get e (first i)=z.val := by
  decide +kernel

theorem played (e : Added) (a : Mask) (ne : a≠0) :
    (game e).score (dots a)=get e a := by
  induction len : left (dots a) using Nat.strongRecOn generalizing a with
  | ind n ih =>
    have checked := checkedRows e a ne
    have step {b : Mask} (s : (game e).Move (dots a) (dots b)) :
        (game e).score (dots b)=get e b := by
      obtain ⟨x,h,_⟩ := step_exists s
      exact ih _ (len ▸ lowers s) b (fun z => blank (z ▸ h)) rfl
    apply (rule _ _).unique
    constructor
    · rintro ⟨q,m,t⟩
      obtain ⟨b,rfl⟩ := state q
      exact checked.1 b ((move _ _ _).mpr m) ((step m).symm.trans t)
    · intro z u
      have l : get e a<8 := Nat.mod_lt _ (by decide)
      obtain ⟨b,s,w⟩ := checked.2 ⟨z,by omega⟩ u
      have m := (move _ _ _).mp s
      exact ⟨dots b,m,(step m).trans w⟩

theorem opener (e : Added) (i : Dot) :
    (game e).score (single i)=get e (first i) := by
  rw [←start i]
  exact played e _ ((by decide : ∀ i, first i≠0) i)

theorem initial (e : Added) : (game e).value=get e 0 := by
  apply (opening _).unique
  constructor
  · rintro ⟨i,h⟩
    exact (starts e).1 i ((opener e i).symm.trans h)
  · intro z h
    have l : get e 0<8 := Nat.mod_lt _ (by decide)
    obtain ⟨i,v⟩ := (starts e).2 ⟨z,by omega⟩ h
    exact ⟨i,(opener e i).trans v⟩

def scores : List Nat := [2,2,2,2,1,1,0,0,0,3]

theorem list_scores (e : Added) : (game e).value=scores[e.val]'(by change _<10; omega) := by
  rw [initial]
  exact (by decide +kernel : ∀ u : Added, get u 0=scores[u.val]'(by change _<10; omega)) e

theorem right : ∀ i : Dot, (game 9).score (single i)=
    [5,0,1,1,2,2][i.val]'(by change _<6; omega) := by
  intro i; rw [opener]
  exact (by decide +kernel : ∀ x : Dot, get 9 (first x)=[5,0,1,1,2,2][x.val]'(by change _<6; omega)) i

theorem center_reply :
    (game 9).Move (single 0) (dots 13) ∧ (game 9).score (dots 13)=3 := by
  rw [←start 0,←move,played 9 13 (by decide)]
  decide +kernel

open StoneValues.Pair

theorem classification (e : Added) (n : Nat) :
    works e n ↔ scores[e.val]'(by change _<10; omega)=n := by
  rw [testCoins,list_scores]

theorem unique (e : Added) : works e 3 ↔ draw e=(4,5) := by
  rw [testCoins,initial]
  exact (by decide +kernel : ∀ e, get e 0=3 ↔ draw e=(4,5)) e

theorem available (n : Nat) : (∃ e, works e n) ↔ n≤3 := by
  constructor
  · rintro ⟨e,v⟩
    rw [testCoins,initial] at v
    have := (by decide +kernel : ∀ e, get e 0≤3) e
    omega
  · intro h
    have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact ⟨6,(testCoins _ _).mpr ((initial 6).trans rfl)⟩
    · exact ⟨4,(testCoins _ _).mpr ((initial 4).trans rfl)⟩
    · exact ⟨0,(testCoins _ _).mpr ((initial 0).trans rfl)⟩
    · exact ⟨9,(unique 9).mpr rfl⟩

def answer (p : State Dot) (n : Nat) (q : State Dot) (m : Nat) :=
  step 9 p n q m ∧ loses 9 q m

theorem reply_center : answer (some (single 0)) 3 (some (dots 13)) 3 :=
  ⟨.inl ⟨center_reply.1,rfl⟩,(equal _ _ _).mpr center_reply.2⟩

def keep (x : Dot) : Nat := [5,0,1,1,2,2][x.val]'(by change _<6; omega)

theorem reply_dot (x : Dot) (h : x≠0) :
    answer (some (single x)) 3 (some (single x)) (keep x) := by
  have r := (by decide +kernel : ∀ x, x≠0 → keep x<3) x h
  exact ⟨.inr ⟨rfl,r⟩,(equal _ _ _).mpr (right x)⟩

theorem reply_coin (n : Nat) (h : n<3) :
    ∃ x : Dot, keep x=n ∧ answer none n (some (single x)) n := by
  have t : ∃ x, keep x=n := by
    have u : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases u with rfl|rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨4,rfl⟩
  obtain ⟨x,u⟩ := t
  exact ⟨x,u,.inl ⟨⟨x,rfl⟩,rfl⟩,(equal _ _ _).mpr ((right x).trans u)⟩

end
end StoneValues.Linear.Coins
