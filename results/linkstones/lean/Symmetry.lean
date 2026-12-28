import Proof

namespace LinkStones

/- Each of the three reflections below preserves the legal moves. -/
structure Reflection where
  f : Square → Square
  twice : ∀ i, f (f i) = i
  edge : ∀ i j, neighbours i j → neighbours (f i) (f j)

def change (g : Reflection) (s : Board) : Board :=
  BitVec.setWidth 64 (BitVec.ofBoolListLE (List.ofFn fun i => s.getLsbD (g.f i).val))

@[simp] theorem has_change (g : Reflection) (s : Board) (i : Square) :
    has (change g s) i ↔ has s (g.f i) := by
  unfold has change
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE]
  simp only [i.isLt, decide_true, Bool.true_and]
  have h : i.val < (List.ofFn fun k => s.getLsbD (g.f k).val).length := by
    rw [List.length_ofFn]; exact i.isLt
  rw [List.getD, List.getElem?_eq_getElem h, List.getElem_ofFn]
  rfl

@[simp] theorem change_twice (g : Reflection) (s : Board) : change g (change g s) = s := by
  apply extBoard
  intro i
  simp [g.twice]

theorem change_legal (g : Reflection) {s t : Board} (h : legal s t) :
    legal (change g s) (change g t) := by
  rw [legal_sub] at h ⊢
  refine ⟨fun e => h.1 (by simpa using congrArg (change g) e),?_,?_⟩
  · intro i hi
    exact (has_change g t i).mpr (h.2.1 _ ((has_change g s i).mp hi))
  intro i hi
  rw [has_or,has_change,has_near]
  rcases (has_or _ _ _).mp (h.2.2 _ ((has_change g t i).mp hi)) with hs|hn
  · exact .inl hs
  obtain ⟨j,hj,he⟩ := (has_near _ _).mp hn
  exact .inr ⟨g.f j,by simpa [g.twice] using hj,by simpa [g.twice] using g.edge _ _ he⟩

theorem same_outcome (g : Reflection) (s : Board) : Wins (change g s) ↔ Wins s := by
  induction s using Wins.induct with
  | case1 s ih =>
    rw [wins_iff, wins_iff s]
    constructor
    · rintro ⟨t,ht,hn⟩
      have ha := change_legal g ht
      rw [change_twice] at ha
      refine ⟨change g t,ha,fun he => hn ?_⟩
      have := (ih _ ((legal_iff _ _).mpr ha)).mpr he
      rwa [change_twice] at this
    · rintro ⟨t,ht,hn⟩
      exact ⟨change g t,change_legal g ht,fun he => hn ((ih t ((legal_iff _ _).mpr ht)).mp he)⟩

def single (i : Square) : Board := (1 : Board) <<< i.val

theorem has_single (i j : Square) : has (single i) j ↔ j = i := by
  simp [has,single,j.isLt,Fin.ext_iff]
  omega

theorem single_outcome (g : Reflection) (i : Square) :
    Wins (single (g.f i)) ↔ Wins (single i) := by
  have e : single (g.f i) = change g (single i) := by
    apply extBoard
    intro j
    rw [has_single,has_change,has_single]
    constructor
    · rintro rfl; exact g.twice i
    · intro h
      simpa [g.twice] using congrArg g.f h
  rw [e,same_outcome]

def vertical : Reflection where
  f i := ⟨i.val/8*8 + (7-i.val%8),by omega⟩
  twice := by intro i; apply Fin.ext; dsimp; omega
  edge := by intro i j; unfold neighbours; dsimp; omega

def horizontal : Reflection where
  f i := ⟨(7-i.val/8)*8 + i.val%8,by omega⟩
  twice := by intro i; apply Fin.ext; dsimp; omega
  edge := by intro i j; unfold neighbours; dsimp; omega

def diagonal : Reflection where
  f i := ⟨i.val%8*8 + i.val/8,by omega⟩
  twice := by intro i; apply Fin.ext; dsimp; omega
  edge := by intro i j; unfold neighbours; dsimp; omega

def representative (i : Square) :=
  let j := if i.val%8 < 4 then i else vertical.f i
  let k := if j.val/8 < 4 then j else horizontal.f j
  if k.val/8 ≤ k.val%8 then k else diagonal.f k

theorem representative_outcome (i : Square) :
    Wins (single (representative i)) ↔ Wins (single i) := by
  have reduce (j : Square) (g : Reflection) (p : Prop) [Decidable p] :
      Wins (single (if p then j else g.f j)) ↔ Wins (single j) := by
    split
    · rfl
    · exact single_outcome g j
  dsimp only [representative]
  rw [reduce,reduce,reduce]

/-- Transport a certificate through the same reflections. -/
def reflect (g : Reflection) (q : Pattern) := (change g q.1,change g q.2)

theorem change_and (g : Reflection) (x y : Board) :
    change g (x &&& y) = change g x &&& change g y := by
  apply extBoard; simp
theorem change_or (g : Reflection) (x y : Board) :
    change g (x ||| y) = change g x ||| change g y := by
  apply extBoard; simp
theorem change_not (g : Reflection) (x : Board) :
    change g (~~~x) = ~~~change g x := by
  apply extBoard; simp
@[simp] theorem change_zero (g : Reflection) : change g 0 = 0 := by
  apply extBoard; simp only [has_change,has_zero,iff_self,implies_true]

theorem change_near (g : Reflection) (x : Board) :
    change g (near x) = near (change g x) := by
  apply extBoard
  intro i
  rw [has_change,has_near,has_near]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨g.f j,by simpa [g.twice] using hj,by simpa [g.twice] using g.edge _ _ he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨g.f j,(has_change _ _ _).mp hj,g.edge _ _ he⟩

theorem reflect_step (g : Reflection) (p : Pattern) (m : Board) :
    nextShape (reflect g p) (change g m) = reflect g (nextShape p m) ∧
    dropped (reflect g p) (change g m) = change g (dropped p m) := by
  simp only [reflect,nextShape,dropped,free,trim,remaining,front,traps,change_near,
    change_not,change_and,change_or,and_self]

theorem change_sub {x y : Board} (g : Reflection) (h : sub x y) :
    sub (change g x) (change g y) := by
  intro i hi
  exact (has_change _ _ _).mpr (h _ ((has_change _ _ _).mp hi))

theorem change_ne {x : Board} (g : Reflection) (h : x ≠ 0) : change g x ≠ 0 :=
  fun e => h (by simpa only [change_twice,change_zero] using congrArg (change g) e)

theorem Ready.reflect (g : Reflection) {q : Pattern} (h : Ready q) :
    Ready (LinkStones.reflect g q) := by
  let family := fun p => ∃ a, Ready a ∧ p = LinkStones.reflect g a
  refine ⟨family,⟨q,h,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ m hm hs hd
  have hs' := change_sub g hs
  change sub _ (change g (change g a.2)) at hs'
  rw [change_twice] at hs'
  have hd' := (reflect_step g a (change g m)).2
  rw [change_twice,hd] at hd'
  have dz : dropped a (change g m) = 0 := by simpa only [change_twice,change_zero] using congrArg (change g) hd'.symm
  obtain ⟨r,hr,hb,hf,hw⟩ := ha.replies _ (change_ne g hm) hs' dz
  have he := (reflect_step g a (change g m)).1
  rw [change_twice] at he
  rw [he]
  refine ⟨change g r,change_ne g hr,change_sub g hb,?_,_,hw,?_⟩
  · rw [(reflect_step _ _ _).2,hf,change_zero]
  · exact (reflect_step _ _ _).1

end LinkStones
