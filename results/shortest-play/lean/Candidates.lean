import ForceCore
namespace Seven.Clock
set_option maxHeartbeats 500000

theorem shortlist {x : Board} (s : ordered x) (h : tests x)
    (par : (weight x+x.f)%4=0) : alternatives x := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold ordered at s
  unfold weight at par
  by_cases z : x.a=0
  · have leftgap : x.b=0 ∨ (x.b=x.c ∧ x.d=x.e) := by
      by_cases g : x.b=0
      · exact .inl g
      have q := b (by omega)
      simp only [near] at q
      right; omega
    have rightgap : x.c=x.d ∨ (x.b=x.c ∧ x.d=x.e) := by
      by_cases g : x.c=x.d
      · exact .inl g
      have q := d (by omega)
      simp only [near] at q
      right; omega
    rcases leftgap with l|l
    · rcases rightgap with r|r
      · have ee : x.e=0 ∨ x.e=2 := by
          by_cases eq : x.d=x.e
          · by_cases zc : x.c=0
            · omega
            have q := c (by omega)
            simp only [near] at q
            omega
          have q := e (by omega)
          simp only [near] at q
          omega
        rcases ee with ee|ee
        · left; omega
        rcases (show x.c=0 ∨ x.c=1 ∨ x.c=2 by omega) with j|j|j
        · right; right; left; omega
        · right; right; right; left; omega
        · right; right; left; omega
      · left; omega
    · left; omega
  have t := a (by omega)
  simp only [near] at t
  by_cases one : x.a=1
  · have g : x.b=1 := by
      by_cases h : x.b=1
      · exact h
      have q := b (by omega)
      simp only [near] at q
      omega
    have e0 : x.d=x.c ∨ x.d=2 ∧ x.c=1 ∧ x.e=3 := by
      by_cases j : x.d=x.c
      · exact .inl j
      have q := d (by omega)
      simp only [near] at q
      omega
    rcases e0 with w|w
    · by_cases h1 : x.c=1
      · right; left; omega
      right; right; right; right; left; omega
    · right; right; right; right; right; omega
  have eq : x.a=2 := by omega
  have i : x.b=2 := by
    by_cases v : x.b=2
    · exact v
    have q := b (by omega)
    simp only [near] at q
    omega
  have k : x.d=x.c := by
    by_cases v : x.d=x.c
    · exact v
    have q := d (by omega)
    simp only [near] at q
    omega
  right; right; left
  omega

end Seven.Clock
