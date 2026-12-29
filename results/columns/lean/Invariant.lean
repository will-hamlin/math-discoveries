import Detector

/-! The order and multiplicity of tickets have no effect. A finite set
of scan states suffices if the initial state belongs, every allowed
column keeps the scan in the set, and the final test holds throughout. -/
namespace Chain

def stamp : List Nat → Nat
  | [] => 0
  | t::ts => (1 <<< t) ||| stamp ts

theorem stamp_bit (ts : List Nat) (i : Nat) : has (stamp ts) i ↔ i ∈ ts := by
  induction ts with
  | nil => simp [stamp]
  | cons t ts ih =>
    have h : has (1 <<< t) i ↔ i = t := by
      simp [has,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
    simp only [stamp,hor,h,ih,List.mem_cons]

def same (s t : State) : Bool :=
  s.p == t.p && s.i == t.i && stamp s.r == stamp t.r

theorem sync {s t : State} (h : same s t = true) (a : Machine) (xs : List Nat) :
    s.p = t.p ∧ s.i = t.i ∧ (possible a s xs ↔ possible a t xs) := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨p,i⟩,e⟩ := h
  have r (j : Nat) : j ∈ s.r ↔ j ∈ t.r := by rw [← stamp_bit,e,stamp_bit]
  refine ⟨p,i,?_⟩
  simp only [possible,p,i,r]

def ending (a : Machine) (s : State) :=
  s.r.any fun t => t % size a.g == 0 && a.fin (t / size a.g)

theorem ending_iff (a : Machine) (s : State) : ending a s = true ↔ possible a s [] := by
  have h (p i : Nat) : future a p i [] ↔ a.fin i = true := by
    constructor
    · rintro ⟨ys,g,e⟩
      cases ys with
      | nil => exact e
      | cons _ _ => contradiction
    · exact fun e => ⟨[],trivial,e⟩
  have e : ¬strict a (left a.g s.p) s.i [] := by
    rintro ⟨ys,g,d,_⟩
    cases ys with
    | nil => exact d rfl
    | cons _ _ => contradiction
  simp only [possible,or_iff_right e,ending,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    usable,List.headD_nil,h]
  have z (k : Nat) : sub k 0 ↔ k = 0 := ⟨sub_zero,by rintro rfl; exact sub_self _⟩
  simp only [z]

inductive Book where
  | page (s : State)
  | join (u v : Book)

def Book.get : Book → Nat → State
  | .page s, _ => s
  | .join u v, i => if i%2 = 0 then u.get (i/2) else v.get (i/2)

def dest (d x : Nat) := (d >>> (24*x)) &&& 16777215

def check (a : Machine) (b : Book) (s : State) (d : Nat) : Bool :=
  (s.p == (size a.g) || a.fin s.i != ending a s) &&
  (List.range (size a.g)).all fun x =>
    if allowed a.g s.p x then same (advance a s x) (b.get (dest d x)) else true

def Ok (a : Machine) (b : Book) (s : State) := ∃ d, check a b s d = true

def Checked (a : Machine) (b : Book) : Book → Prop
  | .page s => Ok a b s
  | .join u v => Checked a b u ∧ Checked a b v

theorem check_page (a : Machine) (b : Book) (s : State) (d : Nat)
    (h : check a b s d = true) : Checked a b (.page s) := ⟨d,h⟩

theorem check_join (a : Machine) (b u v : Book)
    (h : Checked a b u) (k : Checked a b v) : Checked a b (.join u v) := ⟨h,k⟩

theorem Checked.get {a : Machine} {b t : Book} (h : Checked a b t) (i : Nat) :
    Ok a b (t.get i) := by
  induction t generalizing i with
  | page _ => exact h
  | join u v l r =>
    rw [Book.get]
    split
    · exact l h.1 _
    · exact r h.2 _

theorem checked_iff {a : Machine} {b : Book} (hc : Checked a b b)
    {s : State} (hs : Ok a b s) {xs : List Nat} (h : Along a.g s.p xs) :
    a.yes s.i xs ↔ ¬possible a s xs := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨d,m⟩ := hs
    have u := (Bool.and_eq_true _ _).mp m
    have o : s.p ≠ (size a.g) := h
    have ne := u.1
    simp [o] at ne
    rw [← ending_iff]
    change a.fin s.i = true ↔ _
    cases ha : a.fin s.i <;> cases he : ending a s <;> simp_all
  | cons x xs ih =>
    obtain ⟨d,m⟩ := hs
    obtain ⟨hx,ok,tail⟩ := h
    have u := (Bool.and_eq_true _ _).mp m
    have k := List.all_eq_true.mp u.2 x (List.mem_range.mpr hx)
    rw [if_pos ok] at k
    obtain ⟨p,i,r⟩ := sync k a xs
    rw [possible_cons hx,r]
    change Along a.g (advance a s x).p xs at tail
    rw [p] at tail
    change a.yes (advance a s x).i xs ↔ _
    rw [i]
    exact ih (hc.get _) tail

theorem recognized (a : Machine) (b : Book) (hc : Checked a b b)
    (e : b.get 0 = initial a.g) : Kernel a.g (a.yes 0) := by
  intro xs h
  have v := hc.get 0
  rw [e] at v
  have l := checked_iff hc v (xs := xs) h
  simpa only [initial,possible,left,if_true,List.not_mem_nil,false_and,exists_false,or_false,
    strict] using l

end Chain
