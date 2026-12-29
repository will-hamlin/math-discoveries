import Arrange
import Triangle

/-! All Sprague–Grundy values in the fully erasable case. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

def predicted (E : Graph V) (p : SetOf V) :=
  rating (size (E.Hidden p)) (size (E.Free p)) (left p)

/-- Adapt the large target construction in Graph.hit to the triangular threshold. -/
theorem big_move (test : Nat → Nat → Prop)
    (mono : ∀ {h f i j}, i≤h → f≤j → test h f → test i j) (base : ∀ f, test 0 f) (E : Graph V) (p : SetOf V) (h : E.Near p)
    (l : test (size (E.Hidden p)) (size (E.Free p))) (z : Nat) (lo : size (E.Hidden p)≤z)
    (hi : z<left p) :
    ∃ q, E.Move p q ∧ left q=z ∧ test (size (E.Hidden q)) (size (E.Free q)) := by
  have a := split_sizes E p
  by_cases e : left p-z≤size (E.Busy p)
  · obtain ⟨b,subb,n⟩ := pick e
    have ready : sub b (E.Ready p) := fun x t => (subb x t).1
    obtain ⟨m,len⟩ := play_size ready (by omega)
    have shrink := monotone (P:=E.Hidden (take p b)) (Q:=E.Hidden p)
      (fun _ u => old m.1 u)
    have grow := monotone (P:=E.Free p) (Q:=E.Free (take p b))
      (fun x t => keep m.1 t (fun y => (subb x (y.resolve_left t.1.1)).2 t))
    exact ⟨_,m,by omega,mono shrink grow l⟩
  · obtain ⟨u,subu,n⟩ := pick (P:=E.Free p)
      (show left p-z-size (E.Busy p)≤size (E.Free p) by omega)
    let b := fun x => E.Busy p x ∨ u x
    have len : size b=size (E.Busy p)+size u :=
      add (fun x t r => t.2 (subu x r)) (fun _ => Iff.rfl)
    have ready : sub b (E.Ready p) :=
      fun x t => t.elim And.left (fun d => (subu x d).1)
    obtain ⟨m,v⟩ := play_size ready (by omega)
    have empty : size (E.Hidden (take p b))=0 :=
      zero.mpr (h.cleared m.1 (fun _ t => .inr (.inl t)))
    exact ⟨_,m,by omega,by rw [empty]; apply base⟩


theorem high_target (E : Graph V) (p : SetOf V) (h : E.Near p)
    (l : size (E.Hidden p)≤tri (size (E.Free p))) (z : Nat) (lo : size (E.Hidden p)≤z)
    (hi : z<left p) :
    ∃ q, E.Move p q ∧ left q=z ∧ size (E.Hidden q)≤tri (size (E.Free q)) := by
  exact big_move (fun n f => n≤tri f)
    (fun u v w => Nat.le_trans u (Nat.le_trans w (increasing v)))
    (fun _ => Nat.zero_le _) E p h l z lo hi

theorem smaller (a : Peels E p) {k : Nat} (h : k<predicted E p) :
    ∃ q, E.Move p q ∧ predicted E q=k := by
  unfold predicted at h
  by_cases t : k<size (E.Hidden p)
  · obtain ⟨j,d,l,v,w,u,b,e⟩ := aim t h
    obtain ⟨q,m,g,f⟩ := arrange a w v l u
    exact ⟨_,m,by rw [predicted,g,f,rating,if_neg (by omega),e]⟩
  · have long : size (E.Hidden p)≤tri (size (E.Free p)) := by
      apply Nat.le_of_not_gt; intro u
      rw [rating,if_neg (by omega)] at h
      have := small u; omega
    rw [rating,if_pos long] at h
    obtain ⟨q,m,g,b⟩ := high_target _ _ (near a) long k (by omega) h
    exact ⟨_,m,by rw [predicted,rating,if_pos b,g]⟩

theorem different (a : Peels E p) (m : E.Move p q) : predicted E p≠predicted E q := by
  have hp := split_sizes E p
  have hq := split_sizes E q
  have v := left_over m
  have w := monotone (newly a.1 m)
  have d := lowers m
  unfold predicted rating
  split
  · split
    · omega
    · next l =>
      have := small (Nat.lt_of_not_ge l)
      omega
  · next b =>
    have s := small (Nat.lt_of_not_ge b)
    split
    · omega
    · next c =>
      intro e
      have u := same_block e
      rw [u] at e
      have y := same_slot (Nat.lt_of_not_ge c) (by omega) (by omega) e
      have none : size (gains E p q)=0 := by omega
      have free : sub (fresh p q) (E.Free p) := by
        apply byContradiction; intro no
        obtain ⟨x,g⟩ := (active m).mp no
        exact zero.mp none _ g
      have n := (no_change (r:=1) m free).2
      obtain ⟨x,g⟩ := step_exists m
      have : 0<size (fresh p q) := pos.mpr ⟨x,g⟩
      omega

theorem jm (a : Peels E p) : E.score p=predicted E p := by
  induction eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have future_score {q} (m : E.Move p q) : E.score q=predicted E q :=
      ih _ (eq ▸ lowers m) (future a m.1) rfl
    apply (rule E p).unique
    constructor
    · rintro ⟨q,m,e⟩
      exact different a m (e.symm.trans (future_score m))
    · intro k h
      obtain ⟨q,m,e⟩ := smaller a h
      exact ⟨q,m,(future_score m).trans e⟩

theorem maximum (a : Peels E p) :
    E.score p=left p ↔ size (E.Hidden p)≤tri (size (E.Free p)) := by
  rw [jm a,predicted,rating]
  split
  · simp_all
  · next b =>
    have := small (Nat.lt_of_not_ge b)
    have := split_sizes E p
    omega

end
end StoneValues.HiddenGame
