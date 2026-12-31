import Game

/-! Block boundaries and the exact threshold for a whole initial
segment of ordinary heaps to attain the upper bound. -/
namespace Auxiliary

variable {a b c k p M x y T : Nat}

/-- Toggling low bits does not cross an aligned boundary. -/
theorem block (pow : M = 2^k) (d : M ∣ T) (h : b < M) :
    (b ^^^ c) < T ↔ c < T := by
  subst M
  obtain ⟨q,rfl⟩ := d
  rw [Nat.mul_comm (2^k),← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),
      ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),Nat.xor_div_two_pow,
      Nat.div_eq_of_lt h,Nat.zero_xor]

theorem stays (pow : M = 2^k) (d : M ∣ T) (h : b < M) (lo : T ≤ c) :
    T ≤ b ^^^ c := by
  have := block (c:=c) pow d h
  omega

/-- Two numbers in the same aligned block differ only in low bits. -/
theorem within (pow : M = 2^k) (d : M ∣ T)
    (lo : T ≤ x) (hi : x < T + M) (lo' : T ≤ y) (hi' : y < T + M) :
    x ^^^ y < M := by
  subst M
  obtain ⟨q,rfl⟩ := d
  have eq {z : Nat} (l : 2^k * q ≤ z) (u : z < 2^k * q + 2^k) :
      z / 2^k = q := by
    rw [Nat.mul_comm (2^k) q] at l u
    have r := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr l
    have t := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k) (x:=z) (y:=q+1)).mpr
      (by rw [Nat.add_mul, Nat.one_mul]; exact u)
    omega
  have f : (x ^^^ y) / 2^k < 1 := by
    rw [Nat.xor_div_two_pow,eq lo hi,eq lo' hi',Nat.xor_self]
    decide
  simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mp f

theorem slots (f : Nat → Nat) (inj : ∀ i j, f i = f j → i=j)
    (h : ∀ i, i ≤ a → c ≤ f i ∧ f i < T) : a+1 ≤ T-c := by
  have nd : ((List.range (a+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    exact fun {i j} ne e => ne (inj i j e)
  have sub : (List.range (a+1)).map f ⊆ List.range' c (T-c) := by
    intro z hz
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp hz
    have := h i (Nat.le_of_lt_succ (List.mem_range.mp r))
    exact List.mem_range'.mpr ⟨f i - c,by omega,by omega⟩
  simpa using nd.length_le_of_subset sub

/-- Below an aligned boundary, all values below c would give distinct
unused last-heap indices in the interval [c,T). -/
theorem below (pow : M = 2^k) (d : M ∣ T) (h : b < M) (close : T ≤ c+a) :
    T ≤ G a b c := by
  by_cases bad : G a b c < T
  · let f := fun i => G i b c ^^^ b
    have inj : ∀ i j, f i = f j → i=j := by
      intro i j e
      unfold f at e
      have z := congrArg (· ^^^ b) e
      simp only [undo] at z
      have l : ¬ i < j := fun u => Nat.ne_of_lt (strict u b c) z
      have r : ¬ j < i := fun u => Nat.ne_of_lt (strict u b c) z.symm
      omega
    have fit (i) (u : i ≤ a) : c ≤ f i ∧ f i < T := by
      constructor
      · apply Nat.le_of_not_gt
        intro low
        have m : Move i b c 0 b (f i) := by unfold Move; omega
        apply missed m
        rw [plain,Nat.xor_comm]
        exact undo _ _
      · unfold f
        rw [Nat.xor_comm,block pow d h]
        have := step u b c
        omega
    have := slots (a:=a) (c:=c) (T:=T) f inj fit
    omega
  · omega

/-- The exact statement asked for in Boros et al., Conjecture 3,
with no ordering requirement and no restrictions on a. -/
theorem near (pow : M = 2^k) (d : M ∣ T) (h : b < M)
    (left : T ≤ c+a) (right : c ≤ T+a) : G a b c = a+b+c := by
  apply fill
  intro j l
  by_cases v : c ≤ T
  · exact Nat.le_trans v (below pow d (by omega : j < M) left)
  · have := stays pow d (by omega : j < M) (by omega : T ≤ c)
    have := base a j c
    omega

theorem conjecture3 (a b c k j : Nat) (h : b < 2^k)
    (l : j*2^k ≤ c+a) (r : c ≤ j*2^k + a) : G a b c = a+b+c :=
  near rfl (Nat.dvd_mul_left _ _) h l r


theorem upper_low_xor (pow : p = 2^k) (align : (p+p) ∣ T)
    (lo : T ≤ c) (hi : c < T+p) : T+p ≤ p ^^^ c := by
  have dd : p ∣ T := Nat.dvd_trans (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _)) align
  have pos : 0 < p := pow ▸ Nat.two_pow_pos k
  have q : p+p = 2^(k+1) := by rw [Nat.pow_succ,pow]; omega
  have h := stays q align (show p < p+p by omega) lo
  apply Nat.le_of_not_gt
  intro t
  have z := within pow dd h t lo hi
  rw [undo] at z
  omega

/-- The exceptional half-block in the power-of-two row. This is the
part of the earlier power-row formula needed for necessity. -/
theorem power_drop (pow : p = 2^k) (align : (p+p) ∣ T)
    (lo : T+p ≤ c) (hi : c+a < T+(p+p)) : G a p c + p = a+c := by
  induction eq : a+c using Nat.strongRecOn generalizing a c T with
  | ind n ih =>
    have pos : 0 < p := pow ▸ Nat.two_pow_pos k
    have q : p+p = 2^(k+1) := by rw [Nat.pow_succ,pow]; omega
    have d : p ∣ T := Nat.dvd_trans (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _)) align
    have dp : p ∣ T+p := Nat.dvd_add d (Nat.dvd_refl _)
    have bot := base a p c
    have e := top 0 (p ^^^ c) p
    rw [plain,Nat.xor_comm p c,undo] at e
    rw [Nat.xor_comm p c] at bot
    by_cases bad : a+c-p < G a p c
    · obtain ⟨i,j,z,m,t⟩ := hit bad
      unfold Move at m
      by_cases eqb : j=p
      · subst j
        have sm : i+z < n := by omega
        by_cases high : T+p ≤ z
        · have := ih (i+z) sm align high (by omega : z+i < T+(p+p)) rfl
          omega
        by_cases low : T ≤ z
        · have := upper_low_xor pow align low (by omega)
          have := base i p z
          omega
        by_cases old : z+p < T
        · have := top i p z
          omega
        by_cases nearT : T ≤ z+i
        · have := near q align (by omega : p < p+p) nearT (by omega)
          omega
        have prev : (p+p) ∣ T-(p+p) := Nat.dvd_sub align (Nat.dvd_refl _)
        have enough : p+p ≤ T := Nat.le_of_dvd (by omega) align
        have := ih (i+z) sm prev (by omega : T-(p+p)+p ≤ z)
          (by omega : z+i < T-(p+p)+(p+p)) rfl
        omega
      · have same : z=c := by omega
        subst z
        have := stays pow dp (by omega : j < p) lo
        have := base i j c
        omega
    omega

/-- The single row p is a sharp obstruction to attaining the upper
bound simultaneously for all b ≤ B. -/
theorem threshold_aux {B m : Nat} (big : M = 2^m) (pow : p = 2^k)
    (align : M ∣ T) (small : p+p ≤ M) (half : M ≤ B+B) (bound : B < M)
    (lo : T+p ≤ c) (hi : c < T+(p+p)) :
    (∀ b, b ≤ B → G a b c = a+b+c) ↔ T+(p+p) ≤ c+a := by
  have pp : p+p = 2^(k+1) := by rw [Nat.pow_succ,pow]; omega
  have ppM : (p+p) ∣ M := by
    have lt : k+1 ≤ m := by
      by_cases t : m < k+1
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m ≤ k by omega)
        have := Nat.two_pow_pos k
        omega
      omega
    rw [pp,big]
    exact Nat.pow_dvd_pow 2 lt
  have al := Nat.dvd_trans ppM align
  constructor
  · intro h
    have := h p (by omega)
    apply Nat.le_of_not_gt
    intro bad
    have := power_drop pow al lo bad
    have := Nat.two_pow_pos k
    omega
  · intro t b hb
    apply fill
    intro j hj
    by_cases little : j < p+p
    · have edge := Nat.dvd_add al (Nat.dvd_refl (p+p))
      have := below pp edge little t
      omega
    have stay := stays big align (by omega : j < M) (by omega : T ≤ c)
    by_cases bad : j ^^^ c < c
    · have := within pp al stay (by omega) (by omega : T ≤ c) hi
      rw [undo] at this
      omega
    have := base a j c
    omega

def cost (r : Nat) : Nat := if r=0 then 0 else 2^(r.log2+1)-r

/-- The least auxiliary heap making every row through B attain the
sum, written in terms of the residue of c alone. -/
def threshold (B c : Nat) : Nat :=
  if B=0 then 0 else cost (c % 2^(B.log2+1))

theorem sharp (a B c : Nat) :
    (∀ b, b ≤ B → G a b c = a+b+c) ↔ threshold B c ≤ a := by
  by_cases zero : B=0
  · simp [zero,threshold,side]
  rw [threshold,if_neg zero]
  let M := 2^(B.log2+1)
  let T := M*(c/M)
  let r := c%M
  have big : M = 2^(B.log2+1) := rfl
  have align : M ∣ T := Nat.dvd_mul_right _ _
  have e : T+r=c := Nat.div_add_mod c M
  have hi : r < M := Nat.mod_lt c (Nat.two_pow_pos _)
  have bnd : B<M := Nat.lt_log2_self
  have half : M ≤ B+B := by
    have := Nat.log2_self_le zero
    rw [big,Nat.pow_succ]
    omega
  change _ ↔ cost r ≤ a
  by_cases z : r=0
  · rw [cost,if_pos z]
    exact ⟨fun _ => Nat.zero_le _,fun _ b hb =>
      near big align (by omega : b<M) (by omega) (by omega)⟩
  have p := Nat.log2_self_le z
  have h := Nat.lt_log2_self (n:=r)
  rw [Nat.pow_succ] at h
  have k : r.log2 ≤ B.log2 := by
    by_cases t : B.log2+1 ≤ r.log2
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) t
      omega
    omega
  have w : 2^r.log2 + 2^r.log2 ≤ M := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) k
    rw [big,Nat.pow_succ]
    omega
  rw [threshold_aux big (p:=2^r.log2) rfl align w half bnd
      (by omega : T+2^r.log2 ≤ c) (by omega),cost,if_neg z,Nat.pow_succ]
  omega

def witness (B c : Nat) : Nat :=
  if B=0 then 0 else 2^(c % 2^(B.log2+1)).log2

theorem one_test (a B c : Nat) :
    (∀ b, b ≤ B → G a b c = a+b+c) ↔
      G a (witness B c) c = a + witness B c + c := by
  by_cases zero : B=0
  · simp [zero,witness,side]
  let M := 2^(B.log2+1)
  let T := M*(c/M)
  let r := c%M
  have big : M = 2^(B.log2+1) := rfl
  have align : M ∣ T := Nat.dvd_mul_right _ _
  have e : T+r=c := Nat.div_add_mod c M
  have hi : r < M := Nat.mod_lt c (Nat.two_pow_pos _)
  have bnd : B<M := Nat.lt_log2_self
  have half : M ≤ B+B := by
    have := Nat.log2_self_le zero
    rw [big,Nat.pow_succ]
    omega
  by_cases z : r=0
  · have all (b) (hb : b ≤ B) := near (a:=a) (c:=c) big align
      (by omega : b<M) (by omega) (by omega)
    have u : witness B c = 1 := by
      rw [witness,if_neg zero]
      change 2^r.log2 = 1
      rw [z]
      rfl
    exact ⟨fun _ => all _ (by omega : witness B c ≤ B),fun _ => all⟩
  have p := Nat.log2_self_le z
  have h := Nat.lt_log2_self (n:=r)
  rw [Nat.pow_succ] at h
  have k : r.log2 ≤ B.log2 := by
    by_cases t : B.log2+1 ≤ r.log2
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) t
      omega
    omega
  have w : 2^r.log2 + 2^r.log2 ≤ M := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) k
    rw [big,Nat.pow_succ]
    omega
  have obs : witness B c = 2^r.log2 := by rw [witness,if_neg zero]
  rw [obs]
  constructor
  · exact fun e => e _ (by omega)
  · intro e
    rw [threshold_aux big (p:=2^r.log2) rfl align w half bnd
        (by omega : T+2^r.log2 ≤ c) (by omega)]
    have dv : 2^r.log2 + 2^r.log2 ∣ T := by
      rw [← Nat.mul_two,← Nat.pow_succ]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_succ k)) align
    apply Nat.le_of_not_gt
    intro bad
    have := power_drop rfl dv (by omega : T+2^r.log2 ≤ c) bad
    have := Nat.two_pow_pos r.log2
    omega

end Auxiliary
