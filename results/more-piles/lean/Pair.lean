import Period
import Sharp

/-! Translate ordinary pile sizes to the positive, zero-based encoding in
the separate proof of the two-pile move theorem. -/
namespace Caps.Pair
open Pass Pass.Nim
set_option maxHeartbeats 1200000

def pack : Board → Piles
  | [] => []
  | i::x => pile i (pack x)

theorem size (x : Board) : mass (pack x)=x.sum ∧ peak (pack x)=high x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i x ih => simp [pack,high,ih.1,ih.2]

theorem single (x : Board) (z : Piles) :
    z ∈ one (pack x) ↔ ∃ y,Take x y 1 ∧ pack y=z := by
  induction x generalizing z with
  | nil =>
    constructor
    · simp [pack,one]
    · rintro ⟨y,g,_⟩;cases g
  | cons i x ih =>
    cases i with
    | zero =>
      change z ∈ one (pack x) ↔ _
      rw [ih]
      constructor
      · rintro ⟨y,h,rfl⟩;exact ⟨_,.skip 0 h,rfl⟩
      · rintro ⟨y,h,rfl⟩
        cases h with
        | skip _ g => exact ⟨_,g,rfl⟩
    | succ i =>
      change z ∈ one (i::pack x) ↔ _
      simp only [one,List.mem_cons,List.mem_map]
      constructor
      · rintro (rfl|⟨w,h,rfl⟩)
        · exact ⟨_,.hit i (idle x),rfl⟩
        obtain ⟨y,g,rfl⟩ := (ih w).mp h
        exact ⟨_,.skip _ g,rfl⟩
      · rintro ⟨y,h,rfl⟩
        cases h with
        | skip _ g => exact .inr ⟨_,(ih _).mpr ⟨_,g,rfl⟩,rfl⟩
        | hit _ g => rw [← g.zero];exact .inl rfl

theorem double (x : Board) (z : Piles) :
    z ∈ two (pack x) ↔ ∃ y,Take x y 2 ∧ pack y=z := by
  induction x generalizing z with
  | nil =>
    constructor
    · simp [pack,two]
    · rintro ⟨y,g,_⟩;cases g
  | cons i x ih =>
    cases i with
    | zero =>
      change z ∈ two (pack x) ↔ _
      rw [ih]
      constructor
      · rintro ⟨y,h,rfl⟩;exact ⟨_,.skip 0 h,rfl⟩
      · rintro ⟨y,h,rfl⟩
        cases h with
        | skip _ g => exact ⟨_,g,rfl⟩
    | succ i =>
      change z ∈ two (i::pack x) ↔ _
      simp only [two,List.mem_append,List.mem_map]
      constructor
      · rintro (⟨w,h,rfl⟩|⟨w,h,rfl⟩)
        · obtain ⟨y,g,rfl⟩ := (single _ _).mp h
          exact ⟨_,.hit _ g,rfl⟩
        obtain ⟨y,g,rfl⟩ := (ih w).mp h
        exact ⟨_,.skip _ g,rfl⟩
      · rintro ⟨y,h,rfl⟩
        cases h with
        | skip _ g => exact .inr ⟨_,(ih _).mpr ⟨_,g,rfl⟩,rfl⟩
        | hit _ g => exact .inl ⟨_,(single _ _).mpr ⟨_,g,rfl⟩,rfl⟩

theorem bridge (x : Board) (n : Nat) : L 2 (n::x)=D (pack x) n := by
  rw [equal 2 (by decide)]
  induction eq : x.sum+n using Nat.strongRecOn generalizing x n with
  | ind r ih =>
    have e : (game 2).opt x n=nim.opt (pack x) n := by
      funext j;apply propext
      constructor
      · rintro (⟨m,rfl,rfl⟩|⟨y,⟨t,g,l,u⟩,rfl|⟨m,rfl,rfl⟩⟩|⟨y,⟨_,g⟩,rfl⟩)
        · exact .inl ⟨m,rfl,(ih (x.sum+m) (by omega) x m rfl).symm⟩
        · have a : t=1 := by omega
          subst t;have := g.sum
          exact .inr (.inl ⟨_,(single _ _).mpr ⟨_,g,rfl⟩,
            .inl (ih (y.sum+n) (by omega) y n rfl).symm⟩)
        · have a : t=1 := by omega
          subst t;have := g.sum
          exact .inr (.inl ⟨_,(single _ _).mpr ⟨_,g,rfl⟩,
            .inr ⟨m,rfl,(ih (y.sum+m) (by omega) y m rfl).symm⟩⟩)
        · have := g.sum
          exact .inr (.inr ⟨_,(double _ _).mpr ⟨_,g,rfl⟩,
            (ih (y.sum+n) (by omega) y n rfl).symm⟩)
      · rintro (⟨m,rfl,rfl⟩|⟨z,l,rfl|⟨m,rfl,rfl⟩⟩|⟨z,l,rfl⟩)
        · exact .inl ⟨m,rfl,ih (x.sum+m) (by omega) x m rfl⟩
        · obtain ⟨y,g,rfl⟩ := (single x z).mp l
          have := g.sum
          exact .inr (.inl ⟨y,⟨1,g,by decide,by decide⟩,
            .inl (ih (y.sum+n) (by omega) y n rfl)⟩)
        · obtain ⟨y,g,rfl⟩ := (single x z).mp l
          have := g.sum
          exact .inr (.inl ⟨y,⟨1,g,by decide,by decide⟩,
            .inr ⟨m,rfl,ih (y.sum+m) (by omega) y m rfl⟩⟩)
        · obtain ⟨y,g,rfl⟩ := (double x z).mp l
          have := g.sum
          exact .inr (.inr ⟨y,⟨by decide,g⟩,
            ih (y.sum+n) (by omega) y n rfl⟩)
    have a := (game 2).law x n;rw [e] at a
    exact rule_eq a (nim.law _ _)

theorem pair : Period 2 ∧ Witness 2 := by
  constructor
  · intro x n h m
    have := size x
    rw [bridge,bridge]
    exact Pass.Nim.period _ _ (by omega) (by omega)
  · unfold Witness
    dsimp only
    rw [bridge,bridge]
    exact answered.2

theorem stable (x : Board) (n : Nat) (h : high x≤n) (l : 2≤n) (m : x.sum≤n+2*2) :
    L 2 ((n+2)::x)%2=L 2 (n::x)%2 := by
  rw [bridge,bridge]
  unfold D
  have := size x
  obtain ⟨s,r⟩ := Pass.Nim.window (pack x) n (by omega) (by omega) l
  by_cases e : nim.D (pack x) (n+2)%2=0
  · have t := nim.recover (pack x) n s e
    unfold Arena.shifts at t; omega
  by_cases a : nim.D (pack x) n%2=0
  · have u : nim.D (pack x) (n+1)%2=1 := by
      by_cases v : nim.D (pack x) (n+1)%2=0
      · have := (nim.law (pack x) (n+1)).delay v _ (.inl ⟨n,rfl,rfl⟩); omega
      · omega
    change nim.D (pack x) (n+3)=nim.D (pack x) (n+1)+2 at r
    have v : nim.D (pack x) (n+3)%2=1 := by omega
    unfold Arena.pairs Arena.duo at s
    rw [eo a u,oo (show nim.D (pack x) (n+2)%2=1 by omega) v] at s
    omega
  omega

end Caps.Pair
