import Proof
open LinkStones
namespace Packed
/- A natural number stores consecutive 64-bit boards. Each word is called a
   lane. Boolean operations below check all replies to one pattern together.
   The soundness lemmas recover a game-theoretic statement in each lane. -/

abbrev Q := Pattern
abbrev P := Nat × Nat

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
def nearby (n x : Nat) : Nat :=
   ((x <<< 1) &&& dup n 0xfefefefefefefefe) ||| ((x >>> 1) &&& dup n 0x7f7f7f7f7f7f7f7f)
   ||| ((x <<< 8) &&& dup n 0xffffffffffffff00) ||| ((x >>> 8) &&& dup n 0x00ffffffffffffff)

def pair (n : Nat) (q : Q) : P := (dup n q.1, dup n q.2)
def step (n : Nat) (q : P) (m : Nat) : Nat × P :=
  let x := q.1 &&& nearby n m
  let w := q.1 &&& inv n (nearby n m)
  let b := (q.2 &&& inv n m) ||| x
  let d := nearby n w
  (b &&& inv n d, w &&& d, b &&& inv n (nearby n (w &&& inv n d)))

def cat (n a b : Nat) := (a &&& (ones n * max64)) ||| (b <<< (64*n))
def singleton (i : Nat) : Board := (1 : Board) <<< i
def enum : List Nat → Nat
  | [] => 0
  | i::js =>
    let x := enum js
    let n := 2^js.length
    cat n x (x ||| dup n (singleton i))
inductive Tree where
  | leaf (q : Q)
  | branch (a b : Tree)

def mix (s a b : Nat) : Nat := a ^^^ ((a ^^^ b) &&& s)
def draw (n code : Nat) : Tree → P
  | .leaf q => pair n q
  | .branch a b =>
    let x := draw n (code >>> 1) a
    let y := draw n (code >>> 1) b
    let s := select n code
    (mix s x.1 y.1, mix s x.2 y.2)

def verify (q : Q) (piv : List Nat) (replies dest : Nat) (tree : Tree) : Bool :=
  let n := 2^piv.length
  let m := enum piv
  let a := step n (pair n q) m
  let t := step n a.2 replies
  let goal := draw n dest tree
  let need := lit n m &&& inv n (lit n a.1)
  let fail := inv n (lit n replies) ||| (replies &&& inv n a.2.2) ||| t.1 |||
    (t.2.1 ^^^ goal.1) ||| (t.2.2 ^^^ goal.2)
  need &&& fail == 0

def covers : List Nat → Board
  | [] => 0
  | i::is => singleton i ||| covers is

def lane (i x : Nat) : Board := BitVec.ofNat 64 (x >>> (64*i))

def extract (i : Nat) (x : P) : Q := (lane i x.1, lane i x.2)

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

private theorem border : ∀ j : Square,
    (0xfefefefefefefefe : Board).getLsbD j.val = decide (j.val % 8 ≠ 0) ∧
    (0x7f7f7f7f7f7f7f7f : Board).getLsbD j.val = decide (j.val % 8 ≠ 7) ∧
    (0xffffffffffffff00 : Board).getLsbD j.val = decide (8 ≤ j.val) ∧
    (0x00ffffffffffffff : Board).getLsbD j.val = decide (j.val < 56) := by
  decide +kernel

theorem lane_nearby {i n : Nat} (hi : i < n) (x : Nat) :
    lane i (nearby n x) = near (lane i x) := by
  simp only [nearby,lor,land,lane_dup hi,near]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨hm, hp, hd, hu⟩ := border ⟨j,hj⟩
  dsimp only at hm hp hd hu
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,hm,hp,hd,hu,view hj,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have left : ((decide (64*i+j ≥ 1) && x.testBit (64*i+j-1)) && decide (j%8 ≠ 0)) =
      ((decide (j<64) && !decide (j<1) && (lane i x).getLsbD (j-1)) && decide (j%8 ≠ 0)) := by
    by_cases h : j%8 = 0
    · simp [h]
    · have h1 : 1 ≤ j := by omega
      rw [view (show j-1<64 by omega), show 64*i+j-1 = 64*i+(j-1) by omega]
      simp [h, hj, show 64*i+j ≥ 1 by omega, show ¬j < 1 by omega]
  have right : (x.testBit (1+(64*i+j)) && decide (j%8 ≠ 7)) =
      ((lane i x).getLsbD (1+j) && decide (j%8 ≠ 7)) := by
    by_cases h : j%8 = 7
    · simp [h]
    · rw [view (show 1+j<64 by omega),show 1+(64*i+j)=64*i+(1+j) by omega]
  have down : ((decide (64*i+j ≥ 8) && x.testBit (64*i+j-8)) && decide (8 ≤ j)) =
      (decide (j<64) && !decide (j<8) && (lane i x).getLsbD (j-8)) := by
    by_cases h : j<8
    · simp [h,show ¬8 ≤ j by omega]
    · rw [view (show j-8<64 by omega),show 64*i+j-8 = 64*i+(j-8) by omega]
      simp [h,hj,show 64*i+j ≥ 8 by omega,show 8 ≤ j by omega]
  have up : (x.testBit (8+(64*i+j)) && decide (j<56)) = (lane i x).getLsbD (8+j) := by
    by_cases h : j<56
    · rw [view (show 8+j<64 by omega),show 8+(64*i+j)=64*i+(8+j) by omega]
      simp [h]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 8+j)]
      simp [h]
  rw [left,right,down,up]

theorem extract_pair {i n : Nat} (hi : i < n) (q : Q) :
    extract i (pair n q) = q := by
  simp only [extract,pair,lane_dup hi]

theorem lane_step {i n : Nat} (hi : i < n) (q : P) (m : Nat) :
    lane i (step n q m).1 = dropped (extract i q) (lane i m) ∧
    extract i (step n q m).2 = nextShape (extract i q) (lane i m) := by
  simp only [extract,step,land,lor,lane_inv hi,lane_nearby hi]
  exact ⟨rfl,rfl⟩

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

def Sound : Tree → Prop
  | .leaf q => Ready q
  | .branch x y => Sound x ∧ Sound y

theorem lane_mix {i n : Nat} (hi : i < n) (s a b : Nat) :
    lane i (mix (select n s) a b) =
    if s.testBit (64*i) then lane i b else lane i a := by
  rw [mix,lxor,land,lxor,lane_select hi]
  split
  · rw [BitVec.and_allOnes,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · rw [show (0 : Board) = 0#64 by rfl, BitVec.and_zero,BitVec.xor_zero]

/-- Each lane of the binary selection tree returns a previously certified pattern.
    No correctness assumption is made about the index supplied by the search. -/
theorem draw_ready (tree : Tree) (h : Sound tree) {i n : Nat} (hi : i < n) (code : Nat) :
    Ready (extract i (draw n code tree)) := by
  induction tree generalizing code with
  | leaf q =>
    rw [draw,extract_pair hi]
    exact h
  | branch a b ha hb =>
    rw [Sound] at h
    simp only [draw,extract,lane_mix hi]
    split
    · exact hb h.2 _
    · exact ha h.1 _

theorem clean_reply {m b : Board} (h : m &&& ~~~b = 0) : sub m b := by
  intro i hi
  have he := (eqBoard.mp h) i
  simp only [has_and,has_not,has_zero] at he
  grind

theorem true_if_lit {x : Board} (h : ~~~(if x = 0 then (0 : Board)
    else BitVec.allOnes 64) = 0) : x ≠ 0 := by
  intro hz
  rw [if_pos hz] at h
  exact (by decide : ~~~(0 : Board) ≠ 0) h

theorem found (q : Q) (piv : List Nat) (replies dest : Nat) (tree : Tree)
    (prior : Sound tree) (cover : covers piv = q.2)
    (ok : verify q piv replies dest tree = true) : Ready q := by
  apply ready_of_replies
  intro m hm hsub hd
  rw [← cover] at hsub
  obtain ⟨i,hi,em⟩ := enum_all piv m hsub
  let n := 2^piv.length
  let a := step n (pair n q) (enum piv)
  let t := step n a.2 replies
  let goal := draw n dest tree
  have wa : lane i a.1 = 0 := by
    rw [show lane i a.1 = _ from (lane_step hi (pair n q) (enum piv)).1,
      extract_pair hi,em,hd]
  have qa : extract i a.2 = nextShape q m := by
    rw [show extract i a.2 = _ from (lane_step hi (pair n q) (enum piv)).2,
      extract_pair hi,em]
  have f := congrArg (lane i) (eq_of_beq ok)
  change lane i ((lit n (enum piv) &&& inv n (lit n a.1)) &&&
    (inv n (lit n replies) ||| (replies &&& inv n a.2.2) ||| t.1 |||
    (t.2.1 ^^^ goal.1) ||| (t.2.2 ^^^ goal.2))) = lane i 0 at f
  have hin : i < n := hi
  simp only [land,lor,lxor,lane_inv hin,lane_lit hin,lzero,em,wa,
    if_neg (show m ≠ 0#64 from hm),ite_true,
    show (0 : Board) = 0#64 by rfl, BitVec.not_zero,BitVec.allOnes_and,BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff] at f
  obtain ⟨⟨⟨⟨ne,inside⟩,fr⟩,cw⟩,cb⟩ := f
  rw [← qa]
  refine ⟨lane i replies,true_if_lit ne,clean_reply inside,?_,?_⟩
  · exact (lane_step hi a.2 replies).1.symm.trans fr
  · rw [← (lane_step hi a.2 replies).2]
    have dest_eq : extract i t.2 = extract i goal := Prod.ext cw cb
    exact dest_eq.symm ▸ draw_ready tree prior hi dest

#print axioms found

end Packed
