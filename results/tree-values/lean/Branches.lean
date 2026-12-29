import Replies

/-! Consequences of the three-value calculation for starts at a branch. -/
namespace StoneValues.Trees
open Classical Graph Node Small
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {i : Fin n} {q : SetOf (Node l w)}

def headValue (l : Nat) (w : Fin n → Nat) (i : Fin n) :=
  (link l w).score (single (branch i))

theorem live (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    sub (block l w i) ((link l w).Free (single (branch i))) := by
  rintro v ⟨j,rfl⟩
  exact tip_free (p:=single (branch i : Node l w)) rfl j (by simp [single])

theorem heads (l : Nat) (w : Fin n → Nat) (i : Fin n) : w i≤headValue l w i := by
  have b := close (live l w i)
  rw [block_size] at b
  exact b

theorem use_center (m : (link l w).Move (single (branch i)) q) :
    ¬sub (fresh (single (branch i)) q) (block l w i) ↔ q hub := by
  constructor
  · intro no
    apply byContradiction
    intro t
    apply no
    rintro v ⟨a,b⟩
    obtain ⟨y,(e : y=branch i),r⟩ := (m.2.2 _ a b).2
    subst y
    exact ((fork_link v i).mp (((simple l w).2 _ _).mp r)).resolve_left
      (fun g => t (g ▸ a))
  · intro s d
    obtain ⟨_,e⟩ := d hub ⟨s,by simp [single]⟩
    contradiction

theorem head_eq (l : Nat) (w : Fin n → Nat) (i : Fin n) :
    headValue l w i=w i ↔ ∀ q, around l w i q → w i<(link l w).score q := by
  have u := exact_free _ _ (live l w i)
  rw [block_size] at u
  exact u.trans
    ⟨fun h q m => h q m.1 ((use_center m.1).mpr m.2),
     fun h q m t => h q ⟨m,(use_center m).mp t⟩⟩

theorem plus_one (m : around l w i q) (low : (link l w).score q≤w i) :
    w i<headValue l w i := by
  have h := heads l w i
  have a : headValue l w i≠w i :=
    fun e => Nat.not_lt_of_ge low ((head_eq _ _ _).mp e q m)
  omega

theorem no_direct (w : Fin n → Nat) (i : Fin n) (positive : ∀ j, 0<w j) :
    w i<headValue 0 w i := by
  apply plus_one (takeAll _ _ _)
  have u := (sweep_low 0 positive i (by decide : 0≤2)).mpr (by simp [low])
  omega

theorem two_forced (positive : ∀ j, 0<w j) (i : Fin n)
    (a : restCount w i 1=1) (b : restCount w i 2%2=0) (d : w i≤2) :
    headValue 1 w i=w i := by
  apply (head_eq _ _ _).mpr
  intro q m
  apply Nat.lt_of_not_ge
  intro le
  have h := (reply_low positive i m (Nat.le_trans le d)).mp rfl
  unfold low at h
  omega

theorem skip_one (positive : ∀ j, 0<w j) (i : Fin n)
    (a : restCount w i 1%2=0) : w i<headValue 1 w i := by
  have e := (sweep_low 1 positive i (by decide : 1≤2)).mpr (by simp [low,a])
  exact plus_one (takeAll 1 w i) (by have := positive i; omega)

theorem skip_two (positive : ∀ j, 0<w j) (i : Fin n) (h : 2≤w i)
    (a : restCount w i 1%2=1) (b : restCount w i 1≠1 ∨ restCount w i 2%2=1) :
    w i<headValue 1 w i := by
  have e := (sweep_low 1 positive i (by decide : 2≤2)).mpr (by unfold low; omega)
  exact plus_one (takeAll _ _ _) (by omega)

theorem head_one (positive : ∀ j, 0<w j) (i : Fin n)
    (a : restCount w i 1%2=1) (h : w i=1) : headValue 1 w i=1 := by
  apply Eq.trans _ h
  apply (head_eq 1 w i).mpr
  intro q m
  apply Nat.lt_of_not_ge
  intro le
  have t := (reply_low positive i m (show (link 1 w).score q≤2 by omega)).mp rfl
  unfold low at t
  omega

theorem head_two (positive : ∀ j, 0<w j) (i : Fin n)
    (a : restCount w i 1%2=0) (b : restCount w i 1≠0 ∨ restCount w i 2%2=1)
    (h : w i=1) : headValue 1 w i=2 := by
  have x := skip_one positive i a
  have u : headValue 1 w i≤2 := by
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨q,m,e⟩ := (rule (link 1 w) (single (branch i))).2 2 gt
    by_cases t : q hub
    · have d := (reply_low positive i ⟨m,t⟩ (by decide : 2≤2)).mp e
      unfold low at d
      omega
    · have subq := Classical.byContradiction
        (fun no => t ((use_center m).mp no))
      obtain ⟨v,r,s⟩ := step_exists m
      obtain ⟨j,rfl⟩ := subq v ⟨r,s⟩
      have f : ∀ v, (link 1 w).Ready q v → v=hub := by
        rintro v ⟨z,y,k,c⟩
        have l := ((simple _ _).2 _ _).mp c
        by_cases d : y=branch i
        · subst y
          rcases (fork_link _ _).mp l with u|⟨o,rfl⟩
          · exact u
          · have g : o=j := by omega
            subst o
            exact (z r).elim
        · obtain ⟨o,rfl⟩ := subq y ⟨k,d⟩
          exact (z (((tip_link _ _ _).mp l) ▸ m.1 _ rfl)).elim
      have d : (link 1 w).Ready q hub := ⟨t,branch i,m.1 _ rfl,.inr rfl⟩
      rw [one_choice d f] at e
      split at e <;> omega
  omega

theorem head_above_two (positive : ∀ j, 0<w j) (i : Fin n)
    (a : restCount w i 1=0) (b : restCount w i 2%2=0)
    (h : w i=1) : 2<headValue 1 w i := by
  have x := skip_one positive i (by omega)
  have m := takeNone 1 w i
  have s : size (tips i (pairOnly 1 w i))=1 := by
    have u : tips i (pairOnly 1 w i)=block 1 w i := by
      funext v
      apply propext
      constructor
      · exact And.right
      · rintro ⟨j,rfl⟩
        exact ⟨by simp [pairOnly],j,rfl⟩
    rw [u,block_size,h]
  have y := (reply_low positive i m (by decide : 2≤2)).mpr (by unfold low; omega)
  have t : 2≠headValue 1 w i := fun e => changes m.1 (y.trans e)
  omega

end
end StoneValues.Trees
