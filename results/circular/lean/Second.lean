import Openings

/-! A reply to one stone can change the original column and either
of its two neighbors. Every other column must remain blank. Width
t + 3 gives t such untouched columns. -/
open Chain
namespace Circular

def after (t a b c : Nat) := a::b::(List.replicate t 0 ++ [c])

def legal (x a b c : Nat) : Prop :=
  a < 8 ∧ sub x a ∧ sub a (x ||| near graph x) ∧ b < 8 ∧ sub b x ∧
  c < 8 ∧ sub c x ∧ (a ≠ x ∨ b ≠ 0 ∨ c ≠ 0)

instance (x a b c : Nat) : Decidable (legal x a b c) := by
  unfold legal
  infer_instance

theorem back_blank (t p : Nat) : back p (List.replicate (t+1) 0) = 0 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ,back_cons,ih]

theorem target_blank (t : Nat) : List.replicate t 0 ++ [0] = List.replicate (t+1) 0 := by
  rw [blank_join]
  rfl

theorem first_word (r t : Nat) :
    atCut r (t+2) = (2^r)::0::List.replicate (t+1) 0 := by
  rw [atCut,List.replicate_succ]

theorem rear (t x : Nat) (ys : List Nat) :
    Update x 0 (List.replicate (t+1) 0) ys ↔
      ∃ c, c < 8 ∧ sub c x ∧ ys = List.replicate t 0 ++ [c] := by
  induction t generalizing ys with
  | zero =>
    cases ys with
    | nil => simp [Update,List.replicate_succ]
    | cons y ys =>
      cases ys <;> simp [List.replicate_succ,Update,need,cover,sub,Chain.diff]
  | succ t ih =>
    rw [List.replicate_succ]
    cases ys with
    | nil => simp [List.replicate_succ,Update]
    | cons y ys =>
      rw [Update,ih]
      have e : (List.replicate (t+1) 0).headD x = 0 := by rw [List.replicate_succ]; rfl
      rw [e,need_iff]
      have h : sub y (cover graph 0 0 ||| 0) ↔ y = 0 :=
        ⟨fun a => sub_zero (by simpa [cover] using a),by rintro rfl; simp [sub]⟩
      rw [h]
      by_cases he : y = 0
      · subst y
        simp [List.replicate_succ,sub]
      · simp [he,List.replicate_succ]

theorem differs (x a b c t : Nat) :
    x::0::List.replicate (t+1) 0 ≠ after t a b c ↔ a ≠ x ∨ b ≠ 0 ∨ c ≠ 0 := by
  have last : List.replicate (t+1) 0 = List.replicate t 0 ++ [c] ↔ c = 0 := by
    constructor
    · intro e
      have h := congrArg (back 0) e
      rwa [back_blank,back_end,eq_comm] at h
    · rintro rfl
      exact (target_blank t).symm
  simp only [ne_eq,after,List.cons.injEq,last]
  grind

theorem replies (r t : Nat) (ys : List Nat) :
    Turn (atCut r (t+2)) ys ↔
      ∃ a b c, legal (2^r) a b c ∧ ys = after t a b c := by
  rw [Turn,first_word,List.headD_cons,back_cons,back_cons,back_blank]
  have h : (List.replicate (t+1) 0).headD (2^r) = 0 := by rw [List.replicate_succ]; rfl
  constructor
  · rintro ⟨u,v⟩
    cases ys with
    | nil => contradiction
    | cons a ys =>
      obtain ⟨ha,xa,n,u⟩ := u
      cases ys with
      | nil => contradiction
      | cons b ys =>
        obtain ⟨hb,_,m,w⟩ := u
        obtain ⟨c,hc,l,rfl⟩ := (rear _ _ _).mp w
        refine ⟨a,b,c,⟨ha,xa,?_,hb,?_,hc,l,(differs ..).mp v⟩,rfl⟩
        · simpa [cover] using need_iff.mp n
        · rw [h] at m
          simpa [cover] using need_iff.mp m
  · rintro ⟨a,b,c,⟨ha,xa,n,hb,m,hc,l,v⟩,rfl⟩
    refine ⟨⟨ha,xa,need_iff.mpr ?_,hb,by simp [sub],need_iff.mpr ?_,
      (rear ..).mpr ⟨c,hc,l,rfl⟩⟩,(differs ..).mpr v⟩
    · simpa [cover] using n
    · rw [h]
      simpa [cover] using m

noncomputable def mark (t a b c : Nat) :=
  Cylinder.fin (Cylinder.go (drift (Cylinder.go (Cylinder.go 0 a) b) t) c)

theorem read_after (t a b c : Nat) :
    Cylinder.yes 0 (after t a b c) ↔ mark t a b c = true := by
  simp only [after,Machine.yes,Machine.read,through,mark,drift]

theorem turns (k : Kernel (Cylinder.yes 0)) {r : Nat} (hr : r < 3)
    (t : Nat) (ys : List Nat) :
    (Turn (atCut r (t+2)) ys ∧ Loss ys) ↔
      ∃ a b c, legal (2^r) a b c ∧ mark t a b c = true ∧ ys = after t a b c := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨a,b,c,o,rfl⟩ := (replies ..).mp u
    rw [k.correct ((initial_ok hr _).grow u),read_after] at h
    exact ⟨a,b,c,o,h,rfl⟩
  · rintro ⟨a,b,c,o,h,rfl⟩
    have u := (replies r t (after t a b c)).mpr ⟨a,b,c,o,rfl⟩
    exact ⟨u,(k.correct ((initial_ok hr _).grow u)).mpr ((read_after ..).mpr h)⟩

end Circular
