import Game

namespace Strip
set_option linter.unusedSimpArgs false

theorem diff_sub (x y : Nat) : sub (x ∖ₘ y) x :=
  subset.mpr fun _ h => ((hdiff _ _ _).mp h).1
theorem inter_left (x y : Nat) : sub (x &&& y) x :=
  subset.mpr fun _ h => ((hand _ _ _).mp h).1
theorem inter_right (x y : Nat) : sub (x &&& y) y :=
  subset.mpr fun _ h => ((hand _ _ _).mp h).2
theorem sub_self (x : Nat) : sub x x := subset.mpr fun _ h => h
theorem incl_left (x y : Nat) : sub x (x ||| y) :=
  subset.mpr fun _ h => (hor _ _ _).mpr (.inl h)
theorem incl_right (x y : Nat) : sub y (x ||| y) :=
  subset.mpr fun _ h => (hor _ _ _).mpr (.inr h)
theorem union_sub {x y z : Nat} (h : sub x z) (g : sub y z) : sub (x ||| y) z :=
  subset.mpr fun i a => ((hor _ _ _).mp a).elim (subset.mp h i) (subset.mp g i)
theorem separate {x y z : Nat} (h : apart x y) (g : sub z y) : apart x z :=
  disjoint.mpr fun i a b => disjoint.mp h i a (subset.mp g i b)
theorem sub_zero {x : Nat} (h : sub x 0) : x = 0 :=
  ext fun i => ⟨subset.mp h i,fun h => (hzero i h).elim⟩
theorem or_ne {x : Nat} (h : x ≠ 0) (y : Nat) : x ||| y ≠ 0 := by
  intro e
  exact h (sub_zero (e ▸ incl_left x y))
theorem sub_diff {x y z : Nat} (h : sub x y) (a : apart x z) : sub x (y ∖ₘ z) :=
  subset.mpr fun i hi => (hdiff _ _ _).mpr ⟨subset.mp h i hi,disjoint.mp a i hi⟩
theorem apart_diff (x y : Nat) : apart (x ∖ₘ y) y :=
  disjoint.mpr fun _ hi => ((hdiff _ _ _).mp hi).2
theorem diff_zero {x y : Nat} : x ∖ₘ y = 0 ↔ sub x y := by
  rw [iseq,subset]
  simp only [hdiff,hzero]
  grind
theorem near_out {x y z : Nat} (h : apart (near x) z) (g : sub y x) : apart (near y) z :=
  (separate h.symm (mono g)).symm

theorem Pos.ext {s t : Pos} (a : s.w = t.w) (b : s.b = t.b) : s = t := by
  cases s; cases t; simp_all

theorem play_both {s : Pos} (hs : s.Valid) (r : Nat) {q : Nat} (hq : sub q s.b) :
    play s (r ||| q) = play (play s r) q := by
  apply Pos.ext <;> apply ext <;> intro i <;>
    have h₁ := disjoint.mp hs i <;>
    have h₂ := subset.mp hq i <;>
    simp only [play,advance,expose,near_or,hand,hor,hdiff] at * <;> grind

theorem lose {s : Pos} (hs : s.Valid)
    (h : ∀ m, legal s m → Wins (play s m)) : ¬Wins s := by
  intro hwin
  obtain ⟨m,hm,h'⟩ := (wins hs).mp hwin
  exact h' (h m hm)

theorem wins_reply {s : Pos} (hs : s.Valid) {m : Nat}
    (h : legal s m) (g : ¬Wins (play s m)) : Wins s :=
  (wins hs).mpr ⟨m,h,g⟩

def clean (s : Pos) : Prop := sub s.b (near s.w)

theorem win_spare {s : Pos} (hs : s.Valid) (h : ¬clean s) : Wins s := by
  let r := s.b ∖ₘ near s.w
  have hr : legal s r := ⟨fun e => h (diff_zero.mp e),diff_sub _ _⟩
  by_cases a : Wins (play s r)
  · obtain ⟨m,hm,b⟩ := (wins (play_valid hs r)).mp a
    have em : expose s r = 0 := (noEdge (apart_diff s.b (near s.w)).symm).symm
    have subm : sub m s.b := by
      refine hm.2.trans ?_
      simp only [play,advance,em,Nat.or_zero]
      exact diff_sub _ _
    apply wins_reply hs (m := r ||| m) ⟨or_ne hr.1 _,union_sub hr.2 subm⟩
    rwa [play_both hs r subm]
  · exact wins_reply hs hr a

theorem clean_of_loss {s : Pos} (hs : s.Valid) (h : ¬Wins s) : clean s :=
  Classical.byContradiction fun hn => h (win_spare hs hn)

theorem size_sub {s t : Pos} (a : sub s.w t.w) (b : sub s.b t.b) : sub s.size t.size :=
  union_sub (a.trans (incl_left _ _)) (b.trans (incl_right _ _))

end Strip
