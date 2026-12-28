/-
Seven vertices and eleven edges. Lean 4.33.1, standard library only.

A graph is a list of 21 Booleans for the unordered pairs, in the order
01,02,12,03,13,23,04,...,56. Vertices 0,...,6 stand for A,B,C,1,2,3,4.
Connectivity means the selected set is nonempty and every partition into
two nonempty sets has a crossing edge. We use the same definition for the
explicit examples and the universal upper bound. The large exact calculation
uses all 2^21 graphs at once, one bit per graph in a natural number.
No graph catalogue, native_decide, extra axioms or external SAT solver.

Run  lean -s 65536 -j 1 Seven.lean
-/
import Std
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Seven

abbrev Graph := List Bool

/-- List all ways to allocate each vertex to exactly one of two sides. -/
def split : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | v::vs =>
    let rest := split vs
    rest.map (fun (l,r) => (v::l,r)) ++ rest.map (fun (l,r) => (l,v::r))

def verts := List.range 7
def subsets := (split verts).map Prod.fst

def ix (i j : Nat) := let v := max i j; v*(v-1)/2 + min i j
def link (g : Graph) (i j : Nat) := g[ix i j]?.getD false

/-- The first vertex is on the left, so each proper cut is tested only once. -/
def connected (g : Graph) : List Nat → Bool
  | [] => false
  | a::s => (split s).all fun (l,r) =>
      r.isEmpty || (a::l).any fun i => r.any (link g i)

def edges (g : Graph) := g.count true
def score (g : Graph) := (subsets.filter (connected g)).length
def profile (g : Graph) :=
  (List.range 8).map (fun k =>
    (subsets.filter fun s => s.length == k && connected g s).length)

def robust (g : Graph) (k : Nat) : Bool :=
  subsets.all (fun s => decide (s.length + k ≤ 7) || connected g s)

def minimumDegree (g : Graph) (k : Nat) : Bool :=
  verts.all fun i => decide (k ≤ (verts.filter fun j => i != j && link g i j).length)

def pairs := (verts.flatMap fun j => (List.range j).map fun i => (i,j))

def X : Graph := pairs.map (fun (i,j) =>
  decide (i < 3 ∧ 3 ≤ j ∧ ¬ (i = 0 ∧ j = 3) ∧ ¬ (i = 1 ∧ j = 4)))

def insert (g : Graph) (i j : Nat) := g.set (ix i j) true
def Y := insert X 0 3
def W := insert X 3 4

theorem index_check :
    (pairs.map fun (i,j) => ix i j) = List.range 21 ∧
    subsets.length = 128 ∧ subsets.Nodup := by decide +kernel

theorem base :
    X.length = 21 ∧ edges X = 10 ∧ minimumDegree X 2 ∧ connected X verts ∧
    robust X 2 ∧ !robust X 3 ∧ link X 0 3 = false ∧ link X 3 4 = false ∧
    score X = 89 := by decide +kernel

theorem moves :
    Y.length = 21 ∧ W.length = 21 ∧ edges Y = 11 ∧ edges W = 11 ∧
    connected Y verts ∧ connected W verts ∧
    robust Y 2 ∧ !robust Y 3 ∧ robust W 3 ∧ !robust W 4 ∧
    score Y = 101 ∧ score W = 99 := by decide +kernel

theorem profiles :
    profile Y = [0,7,11,25,30,20,7,1] ∧ profile W = [0,7,11,22,30,21,7,1] :=
  by decide +kernel

theorem only_connectivity_increase :
    (pairs.filter fun (i,j) => !link X i j && robust (insert X i j) 3)
      = [(3,4)] := by decide +kernel

/- Truth tables packed in naturals. An assignment, called a lane below,
   is obtained by reading a single bit position across all columns. -/
def lane (i : Nat) := fun (x : Nat) => x.testBit i
def readAt (i : Nat) (xs : List Nat) : List Bool := xs.map (lane i)
def high (k : Nat) := ((2^k - 1) <<< k : Nat)
def repeatCol (k x : Nat) := x % (2^k) ||| (x <<< k)
def columns : Nat → List Nat
  | 0 => []
  | d+1 =>
    let k := 2^d
    high k :: (columns d).map (repeatCol k)

theorem repeat_low {i k : Nat} (hi : i < k) (x : Nat) :
    lane i (repeatCol k x) = lane i x := by
  simp [lane, repeatCol, hi, Nat.not_le.mpr hi]

theorem repeat_high (i k x : Nat) :
    lane (k+i) (repeatCol k x) = lane i x := by
  simp [lane, repeatCol, Nat.not_lt.mpr (Nat.le_add_right k i)]

theorem covers (d : Nat) (g : Graph) (len : g.length = d) :
    ∃ i, i < 2^d ∧ readAt i (columns d) = g := by
  induction d generalizing g with
  | zero =>
    simp at len
    subst g
    exact ⟨0, by decide, rfl⟩
  | succ d ih =>
    cases g with
    | nil => simp at len
    | cons b g =>
      obtain ⟨i,hi,hg⟩ := ih g (by simpa using len)
      subst g
      cases b
      · refine ⟨i, by rw [Nat.pow_succ]; omega, ?_⟩
        simp [readAt, columns, List.map_map, Function.comp_def, repeat_low hi]
        simp [lane, high, Nat.not_le.mpr hi]
      · refine ⟨2^d+i, by rw [Nat.pow_succ]; omega, ?_⟩
        simp [readAt, columns, List.map_map, Function.comp_def, repeat_high]
        simp [lane, high, hi]

/- Counting in all lanes simultaneously. Binary digits are least significant
   first. Each wire is one arbitrary-size natural number. -/
def bump (v : Nat) : List Nat → List Nat
  | [] => if v == 0 then [] else [v]
  | u :: us => if v == 0 then u::us else (v ^^^ u) :: bump (v &&& u) us

def counter (wires : List Nat) := wires.foldl (fun acc x => bump x acc) []

def val (i : Nat) : List Nat → Nat
  | [] => 0
  | u::us => (u.testBit i).toNat + 2 * val i us

theorem val_bump (i v : Nat) (xs : List Nat) :
    val i (bump v xs) = val i xs + (v.testBit i).toNat := by
  induction xs generalizing v with
  | nil => by_cases vz : v = 0 <;> simp [vz, bump, val]
  | cons u us ih =>
    by_cases vz : v = 0
    · simp [vz, bump]
    · simp [vz, bump, val, ih]
      cases v.testBit i <;> cases u.testBit i <;> simp <;> omega

theorem val_counter (i : Nat) (wires : List Nat) :
    val i (counter wires) = (readAt i wires).count true := by
  suffices ∀ a, val i (wires.foldl (fun acc x => bump x acc) a) =
      val i a + (readAt i wires).count true by simpa [counter, val] using this []
  induction wires with
  | nil => simp [readAt]
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons, ih, val_bump, readAt, List.map_cons, List.count_cons, lane]
    cases x.testBit i <;> simp <;> omega

def equal (s : Nat) (mask : Nat) : List Nat → Nat
  | [] => if s == 0 then mask else 0
  | b :: bs =>
    let m := if s%2 == 1 then mask &&& b else mask ^^^ (mask &&& b)
    equal (s / 2) m bs

def ge (s : Nat) (mask : Nat) : List Nat → Nat
  | [] => if s == 0 then mask else 0
  | b :: bs =>
    let x := ge (s / 2) mask bs
    if s%2 == 0 then x else ((b &&& x) ||| ge (s/2+1) mask bs)

theorem equal_spec (i s mask : Nat) (bs : List Nat) :
    (equal s mask bs).testBit i = true ↔ mask.testBit i = true ∧ val i bs = s := by
  induction bs generalizing s mask with
  | nil => by_cases hz : s = 0 <;> simp [hz, equal, val, Ne.symm]
  | cons b bs ih =>
    simp only [equal, val, ih]
    split <;> rename_i hs <;> simp at hs <;> simp only [Nat.testBit_and, Nat.testBit_xor] <;>
      cases mask.testBit i <;> cases b.testBit i <;> simp <;> omega

theorem ge_spec (i s mask : Nat) (bs : List Nat) :
    (ge s mask bs).testBit i = true ↔ mask.testBit i = true ∧ s ≤ val i bs := by
  induction bs generalizing s with
  | nil => by_cases hz : s = 0 <;> simp [hz, ge, val]
  | cons b bs ih =>
    simp only [ge, val]
    split <;> rename_i hs <;> simp at hs <;> simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
      Bool.or_eq_true, ih] <;> cases mask.testBit i <;> cases b.testBit i <;> simp <;> omega

/- A parallel implementation of the cut test. The lemmas below identify
   every bit of its output with the Boolean test on the corresponding graph. -/
def parallelLink (g : List Nat) (a b : Nat) := g[ix a b]?.getD 0
def anyOf {α : Type} (s : List α) (f : α → Nat) :=
  s.foldl (fun acc x => acc ||| f x) 0
def allOf {α : Type} (s : List α) (f : α → Nat) (top : Nat) :=
  s.foldl (fun acc x => acc &&& f x) top

def parallelConnected (g : List Nat) (top : Nat) : List Nat → Nat
  | [] => 0
  | a::s => allOf (split s) (fun (l,r) =>
    if r.isEmpty then top else
    anyOf (a::l) fun x => anyOf r (parallelLink g x)) top

theorem parallelLink_spec (i : Nat) (g : List Nat) (a b : Nat) :
    (parallelLink g a b).testBit i = link (readAt i g) a b := by
  simp only [parallelLink, readAt, link, List.getElem?_map]
  cases g[ix a b]? <;> simp [lane]

theorem anyOf_spec {α : Type} (i : Nat) (s : List α) (f : α → Nat) :
    (anyOf s f).testBit i = s.any (fun x => (f x).testBit i) := by
  suffices ∀ init : Nat, (s.foldl (fun acc x => acc ||| f x) init).testBit i =
      (init.testBit i || s.any fun x => (f x).testBit i) by simpa [anyOf] using this 0
  induction s with
  | nil => simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem allOf_spec {α : Type} (i : Nat) (s : List α) (f : α → Nat) (top : Nat) :
    (allOf s f top).testBit i = (top.testBit i && s.all fun x => (f x).testBit i) := by
  unfold allOf
  induction s generalizing top with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_and, List.all_cons, Bool.and_assoc]

theorem parallelConnected_spec (i top : Nat) (ht : top.testBit i = true)
    (g s : List Nat) :
    (parallelConnected g top s).testBit i = connected (readAt i g) s := by
  cases s with
  | nil => simp [connected, parallelConnected]
  | cons a s =>
    simp only [connected, parallelConnected, allOf_spec, ht, Bool.true_and]
    congr 1
    funext lr
    rcases lr with ⟨l,r⟩
    by_cases empty : r.isEmpty = true <;>
      simp [empty, ht, anyOf_spec, parallelLink_spec]

def polynomialAtHalf (g : List Nat) (top : Nat) :=
  counter (subsets.map (parallelConnected g top))

theorem count_bools {α : Type} (s : List α) (f : α → Bool) :
    (s.map f).count true = (s.filter f).length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    cases f a <;> simp

theorem score_spec (i top : Nat) (ht : top.testBit i = true) (g : List Nat) :
    val i (polynomialAtHalf g top) = score (readAt i g) := by
  unfold polynomialAtHalf score
  rw [val_counter]
  unfold readAt
  rw [List.map_map, ← count_bools]
  simp only [Function.comp_def, lane, parallelConnected_spec i top ht, readAt]

def topTable : Nat := 2^(2^21)-1

/-- One bit per labeling. A bit is set if that graph has exactly 11
    edges and at least 102 successful survival patterns. -/
def violations :=
  let g := columns 21
  let candidates := equal 11 topTable (counter g)
  ge 102 candidates (polynomialAtHalf g topTable)

theorem no_violations : violations = 0 := by decide +kernel

theorem universal_maximum (g : Graph) (len : g.length = 21) (m : edges g = 11) :
    score g ≤ 101 := by
  obtain ⟨i,hi,hg⟩ := covers 21 g len
  have ht : topTable.testBit i = true := by
    simp only [topTable, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  have hm : val i (counter (columns 21)) = 11 := by
    rw [val_counter, hg]
    exact m
  have hs := score_spec i topTable ht (columns 21)
  rw [hg] at hs
  apply Nat.le_of_not_gt
  intro h
  have bad : violations.testBit i = true := by
    unfold violations
    rw [ge_spec, equal_spec, hs]
    exact ⟨⟨ht,hm⟩,by omega⟩
  simp [no_violations] at bad

/-- A stronger certificate covering arbitrary positive weights by survivor count. -/
def sizeCount (g : Graph) (k : Nat) :=
  ((subsets.filter fun s => s.length == k).filter (connected g)).length

def boundedBy (g ref : Graph) : Prop :=
  ∀ k ∈ List.range 8, sizeCount g k ≤ sizeCount ref k

def tally (g : List Nat) (k : Nat) :=
  counter ((subsets.filter fun s => s.length == k).map (parallelConnected g topTable))

def exceeded (g : List Nat) (ref : Graph) :=
  anyOf (List.range 8) (fun k => ge (sizeCount ref k+1) topTable (tally g k))

def uncovered :=
  let g := columns 21
  equal 11 topTable (counter g) &&& exceeded g Y &&& exceeded g W

theorem all_covered : uncovered = 0 := by decide +kernel

theorem tally_spec (i : Nat) (ht : topTable.testBit i = true) (g : List Nat) (k : Nat) :
    val i (tally g k) = sizeCount (readAt i g) k := by
  unfold tally sizeCount
  rw [val_counter]
  unfold readAt
  rw [List.map_map, ← count_bools]
  simp only [Function.comp_def, lane, parallelConnected_spec i topTable ht, readAt]

theorem exceeded_spec (i : Nat) (ht : topTable.testBit i = true) (g : List Nat) (ref : Graph) :
    (exceeded g ref).testBit i = false → boundedBy (readAt i g) ref := by
  intro h k hk
  apply Nat.le_of_not_gt
  intro lt
  have hn : (exceeded g ref).testBit i = true := by
    unfold exceeded
    rw [anyOf_spec, List.any_eq_true]
    refine ⟨k,hk,?_⟩
    rw [ge_spec, tally_spec i ht]
    exact ⟨ht,lt⟩
  simp [h] at hn

theorem two_profiles (g : Graph) (len : g.length = 21) (m : edges g = 11) :
    boundedBy g Y ∨ boundedBy g W := by
  obtain ⟨i,hi,hg⟩ := covers 21 g len
  subst g
  have ht : topTable.testBit i = true := by
    simp only [topTable, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  have hm : (equal 11 topTable (counter (columns 21))).testBit i = true := by
    rw [equal_spec, val_counter]
    exact ⟨ht,m⟩
  have hc : uncovered.testBit i = false := by simp [all_covered]
  by_cases hy : (exceeded (columns 21) Y).testBit i = true
  · right
    apply exceeded_spec i ht
    simpa only [uncovered, Nat.testBit_and, hm, hy, Bool.true_and] using hc
  · left
    apply exceeded_spec i ht
    exact Bool.eq_false_iff.mpr hy

theorem sizeCount_profile (g : Graph) :
    (List.range 8).map (sizeCount g) = profile g := by
  unfold profile
  congr 1
  funext k
  simp [sizeCount, List.filter_filter, Bool.and_comm]

def bestAtHalf (g : Graph) : Prop :=
  ∀ h : Graph, h.length = 21 → edges h = edges g → connected h verts → score h ≤ score g

/-- A graph with no leaves admits two insertions. The first is globally
    optimal but fails to survive all pairs of deletions. The second
    survives every such pair. This is the negation witnessed at p = 1/2. -/
theorem counterexample :
    ∃ x : Graph, x.length = 21 ∧ connected x verts ∧ minimumDegree x 2 ∧
    link x 0 3 = false ∧ link x 3 4 = false ∧
    connected (insert x 0 3) verts ∧ bestAtHalf (insert x 0 3) ∧
    robust (insert x 0 3) 3 = false ∧ robust (insert x 3 4) 3 = true ∧
    score (insert x 3 4) < score (insert x 0 3) := by
  obtain ⟨len,_,md,cx,_,_,a,b,_⟩ := base
  obtain ⟨_,_,m,_,cy,_,_,ny,rw,_,sy,sw⟩ := moves
  refine ⟨X,len,cx,md,a,b,cy,?_,?_,rw,?_⟩
  · intro h lh mh _
    change edges h = edges Y at mh
    change score h ≤ score Y
    rw [sy]
    exact universal_maximum h lh (mh.trans m)
  · change robust Y 3 = false
    simpa using ny
  · change score W < score Y
    omega

#print axioms counterexample
#print axioms two_profiles
#print axioms sizeCount_profile
#print axioms only_connectivity_increase
#print axioms profiles
#print axioms index_check
end Seven
