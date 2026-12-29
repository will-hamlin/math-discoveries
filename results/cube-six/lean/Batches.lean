import Lanes
import Choices

/-! Batch verification. Each lane covers one proposed move. Every clean move
outside an explicit exception list needs a reply to a proved loss. The list
is empty on every row used to prove the first player's win. -/
open CubeSix
namespace CubePack

inductive Tree where
  | leaf (w : Board)
  | branch (a b : Tree)

def Sound : Tree → Prop
  | .leaf w => Cold w
  | .branch x y => Sound x ∧ Sound y

def mix (s a b : Nat) : Nat := a ^^^ ((a ^^^ b) &&& s)

def draw (n code : Nat) : Tree → Nat
  | .leaf w => dup n w
  | .branch a b =>
    mix (select n code) (draw n (code >>> 1) a) (draw n (code >>> 1) b)

theorem lane_mix {i n : Nat} (hi : i < n) (s a b : Nat) :
    lane i (mix (select n s) a b) =
    if s.testBit (64*i) then lane i b else lane i a := by
  rw [mix,lxor,land,lxor,lane_select hi]
  split
  · rw [BitVec.and_allOnes,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · rw [show (0 : Board) = 0#64 by rfl, BitVec.and_zero,BitVec.xor_zero]


theorem draw_cold (t : Tree) (h : Sound t) {i n : Nat} (hi : i < n) (code : Nat) :
    Cold (lane i (draw n code t)) := by
  induction t generalizing code with
  | leaf w =>
    rw [draw,lane_dup hi]
    exact h
  | branch a b ha hb =>
    rw [Sound] at h
    rw [draw,lane_mix hi]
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


def rim (n w : Nat) := nearby n w &&& inv n w
def attack (n w : Nat) (mode : Bool) (x : Nat) :=
  if mode then rim n w &&& inv n (nearby n (w &&& inv n x)) else x

def play (n w m : Nat) : Nat × Nat :=
  let x := w &&& nearby n m
  let v := w &&& inv n (nearby n m)
  let b := (rim n w &&& inv n m) ||| x
  (b &&& inv n (nearby n v),v)

theorem lane_rim {i n : Nat} (hi : i < n) (w : Nat) :
    lane i (rim n w) = border (lane i w) := by
  rw [rim,land,lane_nearby hi,lane_inv hi,border]

theorem lane_attack {i n : Nat} (hi : i < n) (w : Nat) (mode : Bool) (x : Nat) :
    lane i (attack n w mode x) = decode (lane i w) mode (lane i x) := by
  cases mode <;> simp only [attack,decode,ite_true,Bool.false_eq_true,ite_false,land,
    lane_rim hi,lane_nearby hi,lane_inv hi]

theorem lane_play {i n : Nat} (hi : i < n) (w m : Nat) :
    lane i (play n w m).1 = dropped (lane i w) (lane i m) ∧
    lane i (play n w m).2 = remaining (lane i w) (lane i m) := by
  simp only [play,land,lor,lane_rim hi,lane_inv hi,lane_nearby hi]
  exact ⟨rfl,rfl⟩

def keep (n u : Nat) : List Board → Nat
  | [] => dup n (BitVec.allOnes 64)
  | j::js => lit n (u ^^^ dup n j) &&& keep n u js

theorem lane_keep {i n : Nat} (hi : i < n) (u : Nat) (xs : List Board)
    (h : ∀ j ∈ xs, lane i u ≠ j) :
    lane i (keep n u xs) = BitVec.allOnes 64 := by
  induction xs with
  | nil => rw [keep,lane_dup hi]
  | cons j js ih =>
    have a : lane i u ^^^ j ≠ 0 := fun he =>
      h j (by simp) (BitVec.xor_eq_zero_iff.mp he)
    rw [keep,land,lane_lit hi,lxor,lane_dup hi,if_neg a,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),BitVec.and_self]

def verify (xs : List Board) (w : Board) (mode : Bool) (s : Board) (piv : List Nat)
    (rs ids : Nat) (t : Tree) : Bool :=
  let n := 2^piv.length
  let m := attack n (dup n w) mode (dup n s ||| enum piv)
  let a := play n (dup n w) m
  let b := play n a.2 rs
  let need := lit n m &&& inv n (lit n a.1)
  let linked := lit n (b.2 &&& nearby n b.2)
  let bad := inv n (lit n rs) ||| (rs &&& inv n (rim n a.2)) ||| b.1 |||
    (linked &&& (b.2 ^^^ draw n ids t))
  keep n m xs &&& (need &&& bad) == 0

def Covered (xs : List Board) (w : Board) (mode : Bool) (s : Board) (piv : List Nat) : Prop :=
  ∀ i < 2^piv.length,
    let m := decode w mode (s ||| lane i (enum piv))
    Clean w m → (∀ j ∈ xs, m ≠ j) → ∃ r, Clean (remaining w m) r ∧ Cold (remaining (remaining w m) r)

theorem found (xs : List Board) (w : Board) (mode : Bool) (s : Board) (piv : List Nat)
    (rs ids : Nat) (t : Tree) (ht : Sound t) (ok : verify xs w mode s piv rs ids t = true) :
    Covered xs w mode s piv := by
  intro i hi m h keep_m
  let n := 2^piv.length
  have hin : i < n := hi
  let u := attack n (dup n w) mode (dup n s ||| enum piv)
  let a := play n (dup n w) u
  let b := play n a.2 rs
  have hu : lane i u = m := by
    simp only [u,lane_attack hin,lor,lane_dup hin]
    rfl
  have ha : lane i a.1 = 0 := by
    rw [show lane i a.1 = _ from (lane_play hin _ _).1,lane_dup hin,hu,h.2.2]
  have hw : lane i a.2 = remaining w m := by
    rw [show lane i a.2 = _ from (lane_play hin _ _).2,lane_dup hin,hu]
  have hv : lane i b.2 = remaining (remaining w m) (lane i rs) := by
    rw [show lane i b.2 = _ from (lane_play hin _ _).2,hw]
  have he : lane i (keep n u xs) = BitVec.allOnes 64 := by
    apply lane_keep hin
    rw [hu]
    exact keep_m
  rw [show verify xs w mode s piv rs ids t =
    (keep n u xs &&& ((lit n u &&& inv n (lit n a.1)) &&&
    (inv n (lit n rs) ||| (rs &&& inv n (rim n a.2)) ||| b.1 |||
    (lit n (b.2 &&& nearby n b.2) &&& (b.2 ^^^ draw n ids t)))) == 0) from rfl] at ok
  have hf := congrArg (lane i) (eq_of_beq ok)
  rw [land,he,BitVec.allOnes_and] at hf
  change lane i ((lit n u &&& inv n (lit n a.1)) &&&
    (inv n (lit n rs) ||| (rs &&& inv n (rim n a.2)) ||| b.1 |||
    (lit n (b.2 &&& nearby n b.2) &&& (b.2 ^^^ draw n ids t)))) = lane i 0 at hf
  simp only [land,lor,lxor,lane_inv hin,lane_lit hin,lzero,lane_rim hin,lane_nearby hin,
    hu,ha,hw,if_neg (show m ≠ 0#64 from h.1),ite_true,show (0 : Board) = 0#64 by rfl,
    BitVec.not_zero,BitVec.allOnes_and,BitVec.or_eq_zero_iff] at hf
  obtain ⟨⟨⟨hr,hs⟩,hd⟩,dest⟩ := hf
  refine ⟨lane i rs,⟨true_if_lit hr,clean_reply hs,?_⟩,?_⟩
  · rw [← hw,← (lane_play hin a.2 rs).1]
    exact hd
  rw [← hv]
  by_cases hi' : lane i b.2 &&& near (lane i b.2) = 0
  · exact independent_cold hi'
  · rw [if_neg (show lane i b.2 &&& near (lane i b.2) ≠ 0#64 from hi'),
      BitVec.allOnes_and,BitVec.xor_eq_zero_iff] at dest
    rw [dest]
    exact draw_cold t ht hin _

theorem join (xs : List Board) (w : Board) (mode : Bool) (s : Board) (piv : List Nat) (k : Nat)
    (a : Covered xs w mode s piv) (b : Covered xs w mode (s ||| singleton k) piv) :
    Covered xs w mode s (k::piv) := by
  intro i hi
  rw [List.length_cons,Nat.pow_succ] at hi
  rw [enum]
  by_cases h : i < 2^piv.length
  · rw [cat_left h]
    exact a i h
  · let j := i - 2^piv.length
    have hj : j < 2^piv.length := by unfold j; omega
    rw [show i = 2^piv.length + j by unfold j; omega,cat_right,lor,lane_dup hj,
      BitVec.or_comm _ (singleton k),← BitVec.or_assoc]
    exact b j hj

def Answers (xs : List Board) (w : Board) : Prop :=
  ∀ m, Clean w m → (∀ j ∈ xs, m ≠ j) →
    ∃ r, Clean (remaining w m) r ∧ Cold (remaining (remaining w m) r)

theorem finish_except (xs : List Board) (w : Board) (mode : Bool) (piv : List Nat)
    (hc : Covered xs w mode 0 piv) (hp : covers piv = variables w mode) : Answers xs w := by
  intro m hm
  obtain ⟨x,hs,hx⟩ := enumerate hm mode
  rw [← hp] at hs
  obtain ⟨i,hi,he⟩ := enum_all piv x hs
  have a := hc i hi
  dsimp only at a
  rw [he,show (0 : Board) = 0#64 by rfl,BitVec.zero_or,hx] at a
  exact a hm

theorem finish (w : Board) (mode : Bool) (piv : List Nat)
    (hc : Covered [] w mode 0 piv) (hp : covers piv = variables w mode) : Cold w :=
  cold_of_replies fun m hm => finish_except [] w mode piv hc hp m hm (by simp)

end CubePack
