import Arena

namespace Pass.Arena
open Seven.Clock
set_option maxHeartbeats 1200000
variable {α : Type} (A : Arena α)

theorem still (x : α) (h : ¬ A.active x) (n : Nat) : A.D x n=n := by
  induction n with
  | zero =>
    by_cases e : A.D x 0=0
    · exact e
    obtain ⟨_,q,_⟩ := (A.law x 0).next (by omega)
    rcases q with ⟨_,s,_⟩ | ⟨y,l,_⟩ | ⟨y,l,_⟩
    · omega
    · exact False.elim (h ⟨y,.inl l⟩)
    · exact False.elim (h ⟨y,.inr l⟩)
  | succ n ih =>
    obtain ⟨_,⟨q,_⟩,e⟩ := chosen (A.law x (n+1)) ⟨_,.inl ⟨n,rfl,rfl⟩⟩
    rcases q with ⟨j,s,rfl⟩ | ⟨y,l,_⟩ | ⟨y,l,_⟩
    · have := Nat.succ.inj s; subst j; omega
    · exact False.elim (h ⟨y,.inl l⟩)
    · exact False.elim (h ⟨y,.inr l⟩)

theorem passive (x : α) (h : ¬ A.active x) (n : Nat) :
    A.pairs x n ∧ A.shifts x (n+1) := by
  simp only [pairs,shifts,duo,A.still x h,Nat.add_right_comm n 2 1]
  exact ⟨same_plus _ _,trivial⟩

theorem advance (x : α) (m k : Nat) (h : Best (A.outside x m) k)
    (s : ∀ y,A.joint x y → A.pairs y m)
    (t : ∀ y,A.alone x y → A.shifts y (m+1)) :
    Best (A.outside x (m+2)) (k+2) := by
  constructor
  · rcases h.1 with ⟨y,r,rfl⟩ | ⟨y,r,rfl⟩
    · exact .inl ⟨y,r,s y r⟩
    · exact .inr ⟨y,r,t y r⟩
  · rintro j (⟨y,r,rfl⟩ | ⟨y,r,rfl⟩)
    · rw [show A.duo y (m+2)=_ from s y r]
      exact shift (h.2 _ (.inl ⟨y,r,rfl⟩))
    · change beats (k+2) (A.D y (m+1+2))
      rw [show A.D y (m+1+2)=_ from t y r]
      exact shift (h.2 _ (.inr ⟨y,r,rfl⟩))

theorem recover (y : α) (m : Nat) (s : A.pairs y m) (l : A.D y (m+2)%2=0) :
    A.shifts y m := by
  have q : A.D y (m+1)%2=1 :=
    ((A.law y (m+2)).delay l _ (.inl ⟨m+1,rfl,rfl⟩)).1
  have odd : A.D y (m+3)%2=1 := by
    by_cases g : A.D y (m+3)%2=0
    · have := (A.law y (m+3)).delay g _ (.inl ⟨m+2,rfl,rfl⟩); omega
    · omega
  have h : A.D y (m+2)=A.duo y m+2 := by
    rw [← show A.duo y (m+2)=A.duo y m+2 from s]
    exact (eo l odd).symm
  have k : A.duo y m%2=0 := by omega
  rcases even_member (A.D y m) (A.D y (m+1)) k with ⟨a,_⟩|⟨_,a⟩
  · change A.duo y m=A.D y m at a
    unfold shifts
    omega
  · omega

theorem link (x : α) (m u v : Nat) (hu : Best (A.outside x m) u)
    (hv : Best (A.outside x (m+1)) v)
    (s : ∀ y,A.joint x y → A.pairs y m)
    (t : ∀ y,A.alone x y → A.shifts y m ∨ A.pairs y m)
    (e : v%2=0) :
    (A.D x m%2=1 ∧ A.D x m<v) ∨ (u%2=0 ∧ u≤v) := by
  have soon : ∀ j,A.opt x m j → v=j+2 → A.D x m%2=1 ∧ A.D x m<v := by
    intro j h q
    have a : A.D x m%2=1 := by
      by_cases b : A.D x m%2=0
      · have := (A.law x m).delay b j h; omega
      · omega
    have := (A.law x m).hurry a j h (by omega)
    omega
  rcases hv.1 with ⟨y,r,h⟩ | ⟨y,r,h⟩
  · change better (A.D y (m+1)) (A.D y (m+2))=v at h
    rcases even_member (A.D y (m+1)) (A.D y (m+2)) (by rw [h]; exact e) with ⟨b,l⟩|⟨b,l⟩
    · right
      have w := hu.2 _ (.inl ⟨y,r,rfl⟩)
      have z := trans w (wins (A.D y m) (A.D y (m+1))).2
      unfold beats at z; omega
    · left; apply soon _ (.inr (.inl ⟨y,r,.inl rfl⟩))
      have z := A.recover y m (s y r) l
      unfold shifts at z
      omega
  · left
    apply soon _ (.inr (.inr ⟨y,r,rfl⟩))
    change A.D y (m+2)=v at h
    rcases t y r with j|j
    · exact h.symm.trans j
    · exact h.symm.trans (A.recover y m j (h.symm ▸ e))

theorem transfer (x : α) (m : Nat)
    (s : ∀ y,A.joint x y → A.pairs y m ∧ A.pairs y (m+1))
    (t : ∀ y,A.alone x y → (A.shifts y m ∨ A.pairs y m) ∧ A.shifts y (m+1) ∧ A.shifts y (m+2)) :
    A.pairs x (m+1) ∧ A.shifts x (m+2) := by
  by_cases h : A.active x
  · obtain ⟨u,hu⟩ := A.ext_best x m h
    obtain ⟨v,hv⟩ := A.ext_best x (m+1) h
    have u2 := A.advance x m u hu (fun y a => (s y a).1) (fun y a => (t y a).2.1)
    have v2 := A.advance x (m+1) v hv (fun y a => (s y a).2) (fun y a => (t y a).2.2)
    have z := step _ _ _ _ _ _ _ (A.recur x m u hu) (A.recur x (m+1) v hv)
      (A.recur x (m+2) (u+2) u2) (A.recur x (m+3) (v+2) v2)
      (A.link x m u v hu hv (fun y a => (s y a).1) (fun y a => (t y a).1))
    exact ⟨z.2.1,z.1⟩
  exact A.passive x h (m+1)

end Pass.Arena
