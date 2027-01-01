import Delay
namespace Caps
set_option maxHeartbeats 1300000

theorem scored {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x)
    (p : Cold k x) : Score k x (L k x) := by
  induction e : x.sum using Nat.strongRecOn generalizing x with
  | ind s ih =>
    obtain ⟨r,w⟩ := possible x p
    have ev := (cold_iff hk x h).mp p
    have sub : ∀ y,move k x y → ∀ z,move k y z → Cold k z → Score k z (L k z) := by
      intro y m z l t
      have := down k _ _ m;have := down k _ _ l
      exact ih z.sum (by omega) z (zone_child (zone_child h m) l) t rfl
    have hi : L k x≤r := by
      by_cases t : 0<L k x
      · obtain ⟨_,⟨y,g,rfl⟩,b⟩ := (law k x).next t
        obtain ⟨z,l,f,a⟩ := quick hk x w y g
        have q := a _ (sub _ g _ l f)
        have u := (cold_iff hk z (zone_child (zone_child h g) l)).mp f
        have := (law k y).hurry (by omega) _ ⟨z,l,rfl⟩ u
        omega
      omega
    have lo : r≤L k x := by
      by_cases t : 0<r
      · obtain ⟨y,m,f⟩ := delay hk x h w t
        have u := (law k x).delay ev _ ⟨y,m,rfl⟩
        obtain ⟨_,⟨z,l,rfl⟩,b⟩ := (law k y).next (by omega)
        have g := (cold_iff hk z (zone_child (zone_child h m) l)).mpr (by omega)
        have := f z l _ (sub _ m _ l g)
        omega
      omega
    rw [show L k x=r by omega]
    exact w

theorem unique {k a b : Nat} (hk : 2≤k) {x : Board} (h : Score k x a) (g : Score k x b) : a=b := by
  simp only [Score,B,C,F] at h g
  omega

theorem identified {k r : Nat} (hk : 2≤k) {x : Board} (h : Zone k x) (s : Score k x r) :
    L k x=r ∧ L k x%2=0 := by
  have p := score_cold s
  exact ⟨unique hk (scored hk x h p) s,(cold_iff hk x h).mp p⟩

theorem at_loss {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) :
    Cold k x ↔ Score k x (L k x) := ⟨scored hk x h,score_cold⟩

theorem win_child {k : Nat} (hk : 2≤k) (x : Board) (h : Zone k x) (t : ¬ Cold k x) :
    ∃ y,move k x y ∧ Score k y (L k y) ∧ L k x=L k y+1 := by
  have v : L k x%2=1 := by have a : L k x%2≠0 := fun v => t ((cold_iff hk x h).mpr v);omega
  obtain ⟨_,⟨y,m,rfl⟩,q⟩ := (law k x).next (by omega)
  have g := zone_child h m
  exact ⟨y,m,scored hk y g ((cold_iff hk y g).mpr (by omega)),q⟩

theorem upper_move {k t : Nat} (hk : 2≤k) {x y : Board} (h : Zone k x)
    (m : move k x y) (s : Score k y t) : L k x≤t+1 := by
  obtain ⟨a,b⟩ := identified hk (zone_child h m) s
  have u : L k x%2=1 := by
    by_cases v : L k x%2=0
    · have := (law k x).delay v _ ⟨y,m,rfl⟩;omega
    · omega
  exact (law k x).hurry u _ ⟨y,m,a⟩ (by omega)

end Caps
