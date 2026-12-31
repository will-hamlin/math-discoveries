import Wires

/-! The exclusions other than marks by the row itself come from rows
of smaller rank. A common additive period for those exclusions lets us
apply the one-row theorem. -/
namespace Many

variable {α : Type} (R : Arena α) (a : Nat) (x : α)

/-- Values seen in earlier columns of this row. -/
def Old (c v : Nat) := ∃ t, t<c ∧ F R a x t=v

/-- All remaining legal options. -/
def Other (c v : Nat) :=
  (∃ i, i<a ∧ (F R i x c=v ∨ Old R i x c v)) ∨
  (∃ i y, i≤a ∧ R.turn x y ∧ F R i y c=v)

def Stable (B P : Nat) :=
  ∀ c, B≤c → F R a x (c+P) = F R a x c + P ∧
    ∀ v, B+a≤v → (Old R a x c v ↔ Old R a x (c+P) (v+P))

def Driver (B P : Nat) :=
  ∀ c v, B≤c → B+a≤v → (Other R a x c v ↔ Other R a x (c+P) (v+P))

variable {R a x} {B P M k S L : Nat}

theorem split (c v : Nat) :
    Has R a x c v ↔ Old R a x c v ∨ Other R a x c v := by
  constructor
  · rintro ⟨i,y,t,m,e⟩
    cases m with
    | first h => exact .inr (.inl ⟨i,h,.inl e⟩)
    | game h w => exact .inr (.inr ⟨i,_,h,w,e⟩)
    | last h w =>
      by_cases l : i<a
      · exact .inr (.inl ⟨i,l,.inr ⟨_,w,e⟩⟩)
      · rw [show i=a by omega] at e
        exact .inl ⟨_,w,e⟩
  · rintro (⟨t,w,e⟩|⟨i,h,e|⟨t,w,e⟩⟩|⟨i,y,h,w,e⟩)
    · exact ⟨a,x,t,.last (Nat.le_refl _) w,e⟩
    · exact ⟨i,x,c,.first h,e⟩
    · exact ⟨i,x,t,.last (by omega) w,e⟩
    · exact ⟨i,y,c,.game h w,e⟩

theorem schedule
    (first : ∀ i, i<a → Stable R i x B P)
    (opt : ∀ i y, i≤a → R.turn x y → Stable R i y B P) :
    Driver R a x B P := by
  intro c v l u
  unfold Other
  apply or_congr
  · apply exists_congr
    intro i
    by_cases lt : i<a
    · obtain ⟨eq,old⟩ := first i lt c l
      rw [eq,old v (by omega),Nat.add_right_cancel_iff]
    · simp [lt]
  · apply exists_congr
    intro i
    apply exists_congr
    intro y
    by_cases le : i≤a
    · by_cases h : R.turn x y
      · rw [(opt i y le h c l).1,Nat.add_right_cancel_iff]
      · simp [h]
    · simp [le]

def atBlock (B P n : Nat) := B+n*P

theorem next (n : Nat) : atBlock B P (n+1) = atBlock B P n + P := by
  simp only [atBlock,Nat.succ_mul,Nat.add_assoc]

theorem repeat_driver (d : Driver R a x B P) (n t z : Nat) :
    Other R a x (atBlock B P n+t) (atBlock B P n+a+z) ↔
      Other R a x (B+t) (B+a+z) := by
  induction n with
  | zero => simp [atBlock]
  | succ n ih =>
    have h : B ≤ atBlock B P n := by unfold atBlock; omega
    rw [next,show atBlock B P n+P+t=atBlock B P n+t+P by omega,
        show atBlock B P n+P+a+z=atBlock B P n+a+z+P by omega]
    exact (d _ _ (by omega) (by omega)).symm.trans ih

noncomputable def history (R : Arena α) (a : Nat) (x : α) (B P n t z : Nat) :=
  Old R a x (atBlock B P n+t) (atBlock B P n+a+z)

noncomputable def choice (R : Arena α) (a : Nat) (x : α) (B P n t : Nat) :=
  F R a x (atBlock B P n+t) - (atBlock B P n+a)

theorem val (pw : M=2^k) (ab : M∣B) (ap : M∣P) (small : R.depth x<M)
    (a n t : Nat) :
    F R a x (atBlock B P n+t) = atBlock B P n+a+choice R a x B P n t := by
  have ad : M∣atBlock B P n := Nat.dvd_add ab (Nat.dvd_trans ap (Nat.dvd_mul_left _ _))
  have := aligned R pw ad small (c:=atBlock B P n+t) (by omega) a
  unfold choice
  omega

noncomputable def bank (pw : M=2^k) (ab : M∣B) (ap : M∣P) (small : R.depth x<M)
    (d : Driver R a x B P) : Bank (R.depth x) P where
  h := history R a x B P
  pick := choice R a x B P
  top := by
    rintro n t z ⟨j,l,e⟩
    have := ceiling R a x j
    omega
  lo := by
    intro n t
    have := ceiling R a x (atBlock B P n+t)
    unfold choice
    omega
  newMark := by
    rintro n t ⟨j,l,e⟩
    rw [← val pw ab ap small] at e
    exact miss (.last (Nat.le_refl _) l) e
  add := by
    intro n t z
    have eq := val pw ab ap small a n t
    unfold history Old
    constructor
    · rintro ⟨j,l,e⟩
      by_cases v : j<atBlock B P n+t
      · exact .inl ⟨j,v,e⟩
      · rw [show j=atBlock B P n+t by omega] at e
        exact .inr (by omega)
    · rintro (⟨j,l,e⟩|e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨atBlock B P n+t,by omega,by omega⟩
  early := by
    intro n m t e
    have en := val pw ab ap small a n t
    have em := val pw ab ap small a m t
    have h := found (show atBlock B P m+a+choice R a x B P n t <
        F R a x (atBlock B P m+t) by omega)
    rcases (split _ _).mp h with old|other
    · exact old
    · have lift := (repeat_driver d n t _).mpr ((repeat_driver d m t _).mp other)
      rw [← en] at lift
      exact False.elim ((rules _ _ _ _).1.1 ((split _ _).mpr (.inr lift)))
  slide := by
    intro n z
    unfold history
    rw [next,Nat.add_zero,show atBlock B P n+P+a+z=atBlock B P n+a+(P+z) by omega]

theorem lift (pw : M=2^k) (ab : M∣B) (ap : M∣P) (big : S<M)
    (mult : ∀ d, 0<d → d≤S → d ∣ L) (small : R.depth x≤S)
    (d : Driver R a x B P) :
    Stable R a x (atBlock B P (2^S)) (L*P) := by
  intro c h
  let n := 2^S
  let t := c - atBlock B P n
  have ce : c=atBlock B P n+t := by unfold t; exact (Nat.add_sub_of_le h).symm
  have diff : atBlock B P (n+L)=atBlock B P n+L*P := by
    simp only [atBlock,Nat.add_mul,Nat.add_assoc]
  have cp : c+L*P=atBlock B P (n+L)+t := by omega
  have sm : R.depth x < M := by omega
  let b := bank pw ab ap sm d
  have e := b.period (L:=L) (fun r u v => mult r u (by omega)) n
    (Nat.pow_le_pow_right (by decide) small)
  have same := b.follow e t
  have l : ¬ b.pick n t < b.pick (n+L) t :=
    fun w => b.newMark n t ((same _).mpr (b.early _ _ _ w))
  have r : ¬ b.pick (n+L) t < b.pick n t :=
    fun w => b.newMark (n+L) t ((same _).mp (b.early _ _ _ w))
  have eq : choice R a x B P n t = choice R a x B P (n+L) t :=
    show b.pick n t=b.pick (n+L) t by omega
  constructor
  · rw [cp,ce,val pw ab ap sm,val pw ab ap sm,eq]
    omega
  · intro v u
    let z := v-(atBlock B P n+a)
    have ve : atBlock B P n+a+z=v := Nat.add_sub_of_le u
    have w := same z
    change history R a x B P n t z ↔ history R a x B P (n+L) t z at w
    unfold history at w
    rwa [← ce,← cp,ve,show atBlock B P (n+L)+a+z=v+L*P by omega] at w

def onset (S M L : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => atBlock (onset S M L r) (L^r*M) (2^S)

theorem align_onset (S M L r : Nat) : M ∣ onset S M L r := by
  induction r with
  | zero => simp [onset]
  | succ r ih =>
    rw [onset,atBlock]
    exact Nat.dvd_add ih (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _))

theorem stable_rank (pw : M=2^k) (big : S<M)
    (mult : ∀ d, 0<d → d≤S → d ∣ L) (r : Nat)
    (small : R.depth x≤S) (rank : a+R.depth x<r) :
    Stable R a x (onset S M L r) (L^r*M) := by
  induction r generalizing x a with
  | zero => omega
  | succ r ih =>
    rw [onset,Nat.pow_succ',Nat.mul_assoc]
    apply lift pw (align_onset _ _ _ _) (Nat.dvd_mul_left _ _) big mult small
    apply schedule
    · exact fun i l => ih small (by omega)
    · intro i y l m
      have := R.down m
      exact ih (by omega) (by omega)

/-- A single explicit onset and additive period works for every fixed
component of depth at most S, and *all* auxiliary heap sizes. -/
theorem universal (pw : M=2^k) (big : S<M)
    (mult : ∀ d, 0<d → d≤S → d ∣ L)
    (small : R.depth x≤S) (a c : Nat)
    (large : onset S M L (S+cap S) ≤ c) :
    F R a x (c+L^(S+cap S)*M) = F R a x c + L^(S+cap S)*M := by
  by_cases h : a < cap S
  · exact (stable_rank pw big mult (S+cap S) small (a:=a) (by omega) c large).1
  · have le : R.depth x+1≤S+1 := by omega
    have hc : cap (R.depth x) ≤ a := by
      have := Nat.mul_le_mul le le
      unfold cap at *
      omega
    rw [full hc,full hc]
    omega

end Many
