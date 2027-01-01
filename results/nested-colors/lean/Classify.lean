import Rigid
namespace Nested
set_option maxHeartbeats 2100000

/-- Plus v x y adds the counts of v to x coordinate by coordinate. The
three lists have the same sequence of quota increases. -/
inductive Plus : Board → Board → Board → Prop
  | nil : Plus [] [] []
  | cons {v x y} (p q d : Nat) (g : Plus v x y) :
      Plus ((p,d)::v) ((q,d)::x) ((q+p,d)::y)

def Preserves (v : Board) :=
  ∀ x y : Board, Plus v x y → (length x%2=0 ↔ length y%2=0)

theorem zero_add (v : Board) : Plus v (clear v) v := by
  induction v with
  | nil => exact .nil
  | cons i v ih =>
    obtain ⟨p,d⟩ := i
    simpa [clear] using Plus.cons p 0 d ih

theorem single_test (a b : Board) (d : Nat) :
    lo (spike (clear a) 0 d (clear b))=hi (spike (clear a) 0 d (clear b)) := by
  let z := (0+(cap (clear a)+d+1+1),d)
  let u := clear a++[z]
  have x : spike (clear a) 0 d (clear b)=u++clear b := by simp [spike,u,z]
  have m := empty_mass a
  have e := zero (empty_mass b).1
  have t : mass u=cap u+1 := by
    simp only [u,z,mass_add,cap_add,mass,cap];omega
  have f : Fits 1 0 u := by
    intro c w g l
    unfold u at g
    rcases List.append_eq_append_iff.mp g with ⟨v,cv,k⟩|⟨v,av,wv⟩
    · have a0 := congrArg List.length k
      simp only [List.length_cons,List.length_nil,List.length_append] at a0
      have := List.length_pos_iff.mpr l
      have j : v=[] := List.length_eq_zero_iff.mp (by omega)
      rw [cv,j,List.append_nil,m.1]
      omega
    · have z0 := m.1
      rw [av,mass_add] at z0
      omega
  have k := attach u (clear b) 1 0 (by omega) f (by omega)
  have l := lower u (clear b) (List.concat_ne_nil z _)
  have s : 0<lo (u++clear b) := by
    by_cases y : lo (u++clear b)=0
    · rw [y,Nat.zero_add,Nat.one_mul] at l;omega
    · omega
  have := adjacent (u++clear b)
  rw [x];omega

theorem test_add (a b : Board) (n d : Nat) :
    Plus (a++(n,d)::b) (spike (clear a) 0 d (clear b)) (spike a n d b) := by
  have add (p : Board) (v x y : Board) (q : Plus v x y) :
      Plus (p++v) (clear p++x) (p++y) := by
    induction p with
    | nil => exact q
    | cons i p ih =>
      obtain ⟨c,j⟩ := i
      simpa [clear] using Plus.cons c 0 j ih
  unfold spike
  rw [(empty_mass a).2,Nat.zero_add,Nat.add_comm n]
  exact add a _ _ _ (.cons _ _ _ (zero_add b))

theorem trials {v : Board} (g : Preserves v) : Trials v := by
  constructor
  · have t := zero (empty_mass v).1
    have f := g _ _ (zero_add v)
    rw [losing,losing] at f
    exact f.mp (by omega)
  · intro a n d b w
    subst v
    have f := g _ _ (test_add a b n d)
    rw [losing,losing] at f
    exact f.mp (single_test a b d)

theorem add_shift {v x y : Board} {r : Nat} (g : Plus v x y)
    (h : shift r (clear v)=v) : y=shift r x := by
  induction g with
  | nil => rfl
  | @cons v x y p q d m ih =>
    have p0 : x=[] ↔ v=[] := by cases m <;> simp
    change shift r ((0,d)::clear v)=(p,d)::v at h
    rw [shift,List.cons.injEq] at h
    rw [shift,ih h.2]
    have e := congrArg Prod.fst h.1
    simp only [Nat.zero_add] at e
    have a : (if clear v=[] then r else 0)=(if x=[] then r else 0) := by simp [clear,p0]
    rw [a] at e
    rw [← e,Nat.add_assoc]

theorem classify (v : Board) :
    Preserves v ↔ ∃ t : Nat, v=shift t (clear v) := by
  constructor
  · intro q;exact ⟨lo v,(rigid (shape (trials q))).symm⟩
  · rintro ⟨t,w⟩ x y h
    rw [add_shift h w.symm]
    by_cases e : x=[]
    · subst x;exact Iff.rfl
    · rw [shift_length t x e];omega

theorem sufficient (v : Board) : Preserves v ↔ Trials v := by
  exact ⟨trials,fun h => (classify v).mpr ⟨_,(rigid (shape h)).symm⟩⟩

end Nested
