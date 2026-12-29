import Hidden
open CubeSix

/-! A natural number stores a list of 64-bit boards, one per lane.
These lemmas justify checking a whole list with a single calculation.
The packing and enumeration adapt the earlier 8 by 8 verifier. -/
namespace CubePack

def max64 : Nat := 18446744073709551615
def ones (n : Nat) := ((1 <<< (64 * n)) - 1) / max64
def dup (n : Nat) (b : Board) := ones n * b.toNat
def inv (n x : Nat) := x ^^^ (ones n * max64)
def select (n x : Nat) := (x &&& ones n) * max64
def squash : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let y := squash k x
    y ||| (y >>> (1 <<< k))
def lit (n x : Nat) := select n (squash 6 x)

def shift (n d : Nat) (lo hi : Board) (x : Nat) : Nat :=
  ((x <<< d) &&& dup n hi) ||| ((x >>> d) &&& dup n lo)

def nearby (n x : Nat) : Nat :=
  shift n 1 0x5555555555555555 0xaaaaaaaaaaaaaaaa x |||
  shift n 2 0x3333333333333333 0xcccccccccccccccc x |||
  shift n 4 0x0f0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0 x |||
  shift n 8 0x00ff00ff00ff00ff 0xff00ff00ff00ff00 x |||
  shift n 16 0x0000ffff0000ffff 0xffff0000ffff0000 x |||
  shift n 32 0x00000000ffffffff 0xffffffff00000000 x

def cat (n a b : Nat) := (a &&& (ones n * max64)) ||| (b <<< (64*n))
def singleton (i : Nat) : Board := (1 : Board) <<< i
def enum : List Nat → Nat
  | [] => 0
  | i::js =>
    let x := enum js
    let n := 2^js.length
    cat n x (x ||| dup n (singleton i))

def covers : List Nat → Board
  | [] => 0
  | i::is => singleton i ||| covers is

def lane (i x : Nat) : Board := BitVec.ofNat 64 (x >>> (64*i))


theorem view {a : Nat} (ha : a < 64) (i x : Nat) :
    (lane i x).getLsbD a = x.testBit (64*i + a) := by
  simp only [lane,BitVec.getLsbD_ofNat,ha,decide_true,Bool.true_and,Nat.testBit_shiftRight]

theorem land (i x y : Nat) : lane i (x &&& y) = lane i x &&& lane i y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,view hj,Nat.testBit_and]

theorem lor (i x y : Nat) : lane i (x ||| y) = lane i x ||| lane i y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or,view hj,Nat.testBit_or]

theorem lxor (i x y : Nat) : lane i (x ^^^ y) = lane i x ^^^ lane i y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_xor,view hj,Nat.testBit_xor]

theorem lzero (i : Nat) : lane i 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [view hj]

theorem ones_succ (n : Nat) : ones (n+1) = 1 + 2^64 * ones n := by
  unfold ones
  rw [Nat.mul_add, Nat.mul_one, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.one_mul, Nat.pow_add]
  have hx := Nat.two_pow_pos (64*n)
  have ha := Nat.mod_add_div (2^(64*n)-1) max64
  have e : (2^(64*n)-1) % max64 = 0 := by
    clear ha hx
    induction n with
    | zero => decide
    | succ n ih =>
      have k := Nat.mod_add_div (2^(64*n)-1) max64
      rw [ih, Nat.zero_add] at k
      have hpos := Nat.two_pow_pos (64*n)
      have e : 2^(64*(n+1))-1 = max64 * (1 + 2^64 * ((2^(64*n)-1)/max64)) := by
        rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
        unfold max64 at *
        omega
      rw [e,Nat.mul_mod_right]
  rw [e] at ha
  apply Nat.div_eq_of_lt_le <;> unfold max64 at * <;> omega

theorem lane_next (i x : Nat) : lane (i+1) x = lane i (x >>> 64) := by
  simp only [lane, show 64*(i+1) = 64+64*i by omega, Nat.shiftRight_add]

theorem ones_drop (n : Nat) : ones (n+1) >>> 64 = ones n := by
  rw [ones_succ, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide)]
  simp

theorem ones_low (n : Nat) : ones (n+1) % 2^64 = 1 := by
  rw [ones_succ,Nat.add_mul_mod_self_left]

theorem tile_mul (x a : Nat) (ha : a < 2^64) {i n : Nat} (hi : i < n) :
    (lane i ((x &&& ones n) * a)).toNat = ((x >>> (64*i)) % 2) * a := by
  induction i generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [lane, Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat]
      rw [Nat.mul_mod, Nat.and_mod_two_pow, ones_low, Nat.and_one_is_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.mod_eq_of_lt ha]
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hx with h|h <;> simp [h,Nat.mod_eq_of_lt ha]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have low : (x &&& ones (n+1)) % 2^64 ≤ 1 := by
        rw [Nat.and_mod_two_pow,ones_low]
        exact Nat.and_le_right
      have e : ((x &&& ones (n+1)) * a) >>> 64 = ((x >>> 64) &&& ones n) * a := by
        let z := x &&& ones (n+1)
        have hlt : (z % 2^64)*a < 2^64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a low) (by simpa using ha)
        have eq : z*a = (z % 2^64)*a + 2^64*(z / 2^64*a) := by
          rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
        change (z*a) >>> 64 = _
        rw [eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hlt, Nat.zero_add, ← Nat.shiftRight_eq_div_pow]
        dsimp [z]
        rw [Nat.shiftRight_and_distrib, ones_drop]
      rw [lane_next, e, ih _ (by omega), show 64*(i+1) = 64+64*i by omega,
        Nat.shiftRight_add]

theorem lane_dup {i n : Nat} (hi : i < n) (v : Board) : lane i (dup n v) = v := by
  apply BitVec.eq_of_toNat_eq
  have ones_at : (ones n >>> (64*i)) % 2 = 1 := by
    induction i generalizing n with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.mul_zero, Nat.shiftRight_zero,
          ← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), ones_low]
    | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [show 64*(i+1) = 64+64*i by omega,Nat.shiftRight_add,ones_drop]
        exact ih (by omega)
  have h := tile_mul (ones n) v.toNat v.isLt hi
  simpa only [dup, Nat.and_self, ones_at, Nat.one_mul] using h

theorem full_lane {i n : Nat} (hi : i < n) :
    lane i (ones n * max64) = BitVec.allOnes 64 :=
  lane_dup hi (BitVec.allOnes 64)

theorem lane_inv {i n : Nat} (hi : i < n) (x : Nat) :
    lane i (inv n x) = ~~~(lane i x) := by
  rw [inv,lxor,full_lane hi,BitVec.xor_allOnes]

theorem lane_select {i n : Nat} (hi : i < n) (x : Nat) :
    lane i (select n x) = if x.testBit (64*i) then BitVec.allOnes 64 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [select,tile_mul x max64 (by decide) hi,
      Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  split
  · rename_i h
    have ht := of_decide_eq_true h
    rw [ht,Nat.one_mul]
    rfl
  · rename_i h
    have hf := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    rw [show x / 2^(64*i) % 2 = 0 by omega,Nat.zero_mul]
    rfl

theorem squash_bit (k x i : Nat) :
    (squash k x).testBit i = true ↔ ∃ j < 2^k, x.testBit (i+j) = true := by
  induction k generalizing i with
  | zero =>
    simp [squash]
  | succ k ih =>
    rw [squash, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, ih, ih,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
    constructor
    · rintro (⟨j,hj,h⟩ | ⟨j,hj,h⟩)
      · exact ⟨j, by omega, h⟩
      · exact ⟨2^k+j, by omega, by rwa [show i+(2^k+j)=2^k+i+j by omega]⟩
    · rintro ⟨j,hj,h⟩
      by_cases hj' : j < 2^k
      · exact .inl ⟨j,hj',h⟩
      · exact .inr ⟨j-2^k, by omega, by rwa [show 2^k+i+(j-2^k)=i+j by omega]⟩

theorem some_bit (x i : Nat) : (squash 6 x).testBit (64*i) = true ↔ lane i x ≠ 0 := by
  rw [squash_bit]
  constructor
  · rintro ⟨j,hj,h⟩ hz
    have y := view (a := j) hj i x
    rw [hz,h] at y
    exact has_zero ⟨j,hj⟩ y
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [view hj]
    rw [show (0 : Board).getLsbD j = false from Bool.eq_false_iff.mpr (has_zero ⟨j,hj⟩)]
    exact Bool.eq_false_iff.mpr (fun hx => he ⟨j, hj, hx⟩)

theorem lane_lit {i n : Nat} (hi : i < n) (x : Nat) :
    lane i (lit n x) = if lane i x = 0 then 0 else BitVec.allOnes 64 := by
  simp only [lit,lane_select hi,some_bit]
  split <;> simp_all


theorem lane_shift {i n d : Nat} {l h : Board} (hi : i < n) (g : Good d l h) (x : Nat) :
    lane i (shift n d l h x) = CubeSix.flip d l h (lane i x) := by
  rw [shift,lor,land,land,lane_dup hi,lane_dup hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [CubeSix.flip,BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    view hj,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rcases g ⟨j,hj⟩ with ⟨hh,hl,hd,_⟩ | ⟨hh,hl,hd,_⟩
  · dsimp only at hh hl hd
    rw [hh,hl,view (show j-d < 64 by omega),show 64*i+j-d=64*i+(j-d) by omega]
    simp [hj,show ¬j < d by omega,show 64*i+j ≥ d by omega]
  · dsimp only at hh hl hd
    rw [hh,hl,view hd,show d+(64*i+j)=64*i+(d+j) by omega]
    simp

theorem lane_nearby {i n : Nat} (hi : i < n) (x : Nat) :
    lane i (nearby n x) = near (lane i x) := by
  simp only [nearby,near,lor,
    lane_shift hi good1,lane_shift hi good2,lane_shift hi good4,
    lane_shift hi good8,lane_shift hi good16,lane_shift hi good32]

theorem cat_left {i n : Nat} (hi : i < n) (a b : Nat) :
    lane i (cat n a b) = lane i a := by
  rw [cat,lor,land,full_lane hi,BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, view hj i (b <<< (64*n)), Nat.testBit_shiftLeft]
  simp [show ¬64*i+j ≥ 64*n by omega]

theorem ones_id (n : Nat) : ones n * max64 = 2^(64*n)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [ones_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ih,
      Nat.mul_add 64 n 1, Nat.mul_one, Nat.pow_add]
    have h := Nat.two_pow_pos (64*n)
    unfold max64
    omega

theorem cat_right (i n a b : Nat) : lane (n+i) (cat n a b) = lane i b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [view hj,view hj,cat,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_id]
  have hm : (2^(64*n)-1).testBit (64*(n+i)+j) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hm, show 64*(n+i)+j-64*n=64*i+j by omega]
  simp [show 64*(n+i)+j ≥ 64*n by omega]

theorem single_cell (k : Nat) (i : Square) : has (singleton k) i ↔ i.val = k := by
  unfold has singleton
  rw [BitVec.getLsbD_shiftLeft]
  have h : (1 : Board).getLsbD (i.val - k) = decide (i.val - k = 0) := by
    exact BitVec.getLsbD_one
  simp only [h,i.isLt,decide_true,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq]
  omega

/-- The list encodes one possible order of the boundary squares.
    Every subset occurs, even if the list has repetitions. -/
theorem enum_all (piv : List Nat) (m : Board) (h : sub m (covers piv)) :
    ∃ i < 2^piv.length, lane i (enum piv) = m := by
  induction piv generalizing m with
  | nil =>
    refine ⟨0,by decide,?_⟩
    rw [enum,lzero]
    apply extBoard
    intro j
    specialize h j
    rw [covers] at h
    exact ⟨fun hz => (has_zero j hz).elim,h⟩
  | cons k js ih =>
    rw [covers] at h
    let v := singleton k
    have hs : sub (m &&& ~~~v) (covers js) := by
      intro j
      specialize h j
      simp only [has_and,has_or,has_not,v] at h ⊢
      grind
    obtain ⟨i,hi,e⟩ := ih _ hs
    rw [List.length_cons,Nat.pow_succ,enum]
    by_cases hh : sub v m
    · refine ⟨2^js.length+i,by omega,?_⟩
      rw [cat_right,lor,e,lane_dup hi]
      apply extBoard
      intro j
      specialize hh j
      simp only [v,has_and,has_or,has_not] at hh ⊢
      grind
    · refine ⟨i,by omega,?_⟩
      rw [cat_left hi,e]
      apply extBoard
      intro j
      have none : ¬(has m j ∧ has v j) := by
        rintro ⟨hm,hv⟩
        apply hh
        intro a ha
        have he : a = j := Fin.ext (((single_cell k a).mp ha).trans ((single_cell k j).mp hv).symm)
        exact he.symm ▸ hm
      simp only [has_and,has_not]
      grind


end CubePack
