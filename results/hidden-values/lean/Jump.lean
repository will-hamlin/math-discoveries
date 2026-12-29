import Value

/-! One extra blank can change the balancing pile from nine to 1,037 coins. -/
namespace StoneValues.HiddenGame.Labels
open Classical Graph
noncomputable section

inductive Item (m b f : Nat)
  | root
  | blank (i : Fin f)
  | row (i : Fin b)
  | reward (i : Fin m)
  deriving DecidableEq

open Item

instance items (m b f : Nat) : Covered (Item m b f) where
  nodes := [.root] ++ (List.finRange f).map blank ++
    (List.finRange b).map row ++ (List.finRange m).map reward
  all x := by cases x <;> simp

variable {m b f : Nat} {R : Fin b → Fin m → Prop}

def layout (R : Fin b → Fin m → Prop) (f : Nat) : Graph (Item m b f)
  | .root,.blank _ | .blank _,.root | .root,.row _ | .row _,.root => True
  | .row i,.reward j | .reward j,.row i => R i j
  | _,_ => False

def origin (m b f : Nat) := single (root : Item m b f)

structure Labels (R : Fin b → Fin m → Prop) : Prop where
  marked : ∀ i, ∃ j, R i j
  singles : ∀ j, ∃ i, ∀ k, R i k ↔ k=j

theorem in_play (x : Item m b f) :
    (layout R f).Ready (origin m b f) x ↔
      (∃ i, blank i=x) ∨ (∃ i, row i=x) := by
  cases x <;> simp [Ready,Touch,origin,single,layout]

theorem asleep (x : Item m b f) :
    (layout R f).Hidden (origin m b f) x ↔ ∃ j, reward j=x := by
  cases x <;> simp [Hidden,Touch,origin,single,layout]

theorem clears (a : Labels R) (f : Nat) : Peels (layout R f) (origin m b f) := by
  constructor
  · intro x h y v
    obtain ⟨i,rfl⟩ := (asleep _).mp h
    obtain ⟨j,rfl⟩ := (asleep _).mp v
    exact fun e => e
  intro x h
  obtain ⟨j,rfl⟩ := (asleep _).mp (core_in _ h)
  obtain ⟨i,u⟩ := a.singles j
  have q := fixed (layout R f) (origin m b f) 1 (row i) (reward j) h ((u j).mpr rfl)
  apply Nat.not_le_of_gt q
  apply Nat.le_trans _ (Nat.le_of_eq (unit (reward (b:=b) (f:=f) j)))
  apply monotone
  rintro z ⟨w,e⟩
  obtain ⟨k,rfl⟩ := (asleep _).mp (core_in _ w)
  exact congrArg reward ((u k).mp e)

theorem blanks (a : Labels R) (f : Nat) :
    size ((layout R f).Free (origin m b f))=f := by
  refine named blank (fun _ _ e => blank.inj e) ?_
  intro x
  constructor
  · intro u
    rcases (in_play _).mp u.1 with h|⟨i,rfl⟩
    · exact h
    obtain ⟨j,e⟩ := a.marked i
    exact (u.2 (reward j) e ((asleep _).mpr ⟨_,rfl⟩)).elim
  · rintro ⟨i,rfl⟩
    refine ⟨(in_play _).mpr (.inl ⟨i,rfl⟩),?_⟩
    intro y k v
    obtain ⟨j,rfl⟩ := (asleep _).mp v
    exact k

theorem rewards (R : Fin b → Fin m → Prop) (f : Nat) :
    size ((layout R f).Hidden (origin m b f))=m :=
  named reward (fun _ _ e => reward.inj e) asleep

theorem amount (m b f : Nat) : left (origin m b f)=m+b+f := by
  have row_size : size (fun x : Item m b f => ∃ i, row i=x)=b :=
    named row (fun _ _ e => row.inj e) (fun _ => Iff.rfl)
  have blank_size : size (fun x : Item m b f => ∃ i, blank i=x)=f :=
    named blank (fun _ _ e => blank.inj e) (fun _ => Iff.rfl)
  have rest : size (fun x : Item m b f => ∃ j, reward j=x)=m :=
    named reward (fun _ _ e => reward.inj e) (fun _ => Iff.rfl)
  have h : size (fun x : Item m b f => (∃ j, reward j=x) ∨ ∃ i, row i=x)=m+b := by
    exact (add (P:=fun x : Item m b f => ∃ j, reward j=x) (Q:=fun x => ∃ i, row i=x)
      (by simp) (fun _ => Iff.rfl)).trans (congr (congrArg Nat.add rest) row_size)
  refine Eq.trans ?_ (congr (congrArg Nat.add h) blank_size)
  apply add
  · rintro x (⟨j,rfl⟩|⟨j,rfl⟩) <;> simp
  · intro x; cases x <;> simp [vacant,origin,single]

theorem all_labels (a : Labels R) (f : Nat) :
    (layout R f).score (origin m b f)=rating m f (m+b+f) := by
  rw [jm (clears a f),predicted,rewards,blanks a,amount]

theorem cliff (n : Nat) (a : Labels R) (t : m=tri (n+1)) :
    (layout R n).score (origin m b n)=m-1 ∧
    (layout R (n+1)).score (origin m b (n+1))=m+b+n+1 := by
  rw [all_labels a,all_labels a,t,rating,rating,if_pos (Nat.le_refl _)]
  have u : tri (n+1)=tri n+n+1 := rfl
  rw [if_neg (by omega),slot,u,show tri n+n+1-1-tri n=n by omega,
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem example_jump {L : Fin 1023 → Fin 10 → Prop} (a : Labels L) :
    (layout L 3).score (origin 10 1023 3)=9 ∧
    (layout L 4).score (origin 10 1023 4)=1037 :=
  cliff 3 a rfl

end
end StoneValues.HiddenGame.Labels
