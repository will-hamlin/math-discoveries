import Tickets

/-! Check legality at the seam when the input ends. The other
columns are covered by closure of the finite certificate. -/
open Chain
namespace Circular

theorem stamp_bit (ts : List Nat) (i : Nat) : has (stamp ts) i ↔ i ∈ ts := by
  induction ts with
  | nil => simp [stamp]
  | cons t ts ih =>
    have h : has (1 <<< t) i ↔ i = t := by
      simp [has,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
    simp only [stamp,hor,h,ih,List.mem_cons]

theorem sync {s t : State} (h : same s t = true) (a : Machine) (f : Nat) (xs : List Nat) :
    s.p = t.p ∧ s.i = t.i ∧ s.b = t.b ∧ (possible a f s xs ↔ possible a f t xs) := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨p,i⟩,v⟩,e⟩ := h
  have r (j : Nat) : j ∈ s.r ↔ j ∈ t.r := by rw [← stamp_bit,e,stamp_bit]
  refine ⟨p,i,v,?_⟩
  simp only [possible,p,i,r]


theorem ending_iff (a : Machine) (f : Nat) (s : State) :
    ending a f s = true ↔ possible a f s [] := by
  have h (p i : Nat) : future a f p i [] ↔ a.fin i = true := by
    constructor
    · rintro ⟨ys,g,e⟩
      cases ys with
      | nil => exact e
      | cons _ _ => contradiction
    · exact fun e => ⟨[],trivial,e⟩
  have e : ¬strict a f s.p s.i [] := by
    rintro ⟨ys,g,d,_⟩
    cases ys with
    | nil => exact d rfl
    | cons _ _ => contradiction
  simp only [possible,or_iff_right e,ending,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    usable,List.headD_nil,h]

variable {a : Machine} {f w : Nat} {b : Book}

theorem sound (hs : Sink a) (hc : Checked a f w b b)
    {s : State} (hv : Ok a f w b s) {xs : List Nat}
    (sz : ∀ t ∈ xs, t < 8)
    (lim : s.b + cuts s.p xs + gap (back s.p xs) f ≤ 1)
    (edge : fringe f (back s.p xs) = w) :
    a.yes s.i xs ↔ ¬possible a f s xs := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨d,u⟩ := hv
    have v := ((Bool.and_eq_true _ _).mp u).1
    simp only [back,cuts,Nat.add_zero] at lim edge
    have h : ¬(s.b + gap s.p f > 1) := by omega
    simp [h,edge] at v
    rw [← ending_iff]
    change a.fin s.i = true ↔ _
    cases ht : a.fin s.i <;> cases he : ending a f s <;> simp_all
  | cons x xs ih =>
    obtain ⟨d,u⟩ := hv
    have v := ((Bool.and_eq_true _ _).mp u).2
    have hx := sz x List.mem_cons_self
    have ok := List.all_eq_true.mp v x (List.mem_range.mpr hx)
    simp only [cuts,back] at lim
    have le : s.b + gap s.p x ≤ 1 := by omega
    dsimp only at ok
    rw [if_pos le] at ok
    obtain ⟨p,i,t,r⟩ := sync ok a f xs
    rw [possible_cons (s.b + gap s.p x) hs hx,r]
    change a.yes (step a s x (s.b + gap s.p x)).i xs ↔ _
    rw [i]
    apply ih (hc.get _) (fun z hz => sz z (List.mem_cons_of_mem _ hz))
    · rw [← p,← t]
      simp only [step]
      omega
    · rw [← p]
      exact edge

/-- Supply only the last-column bits not already available within
the first column. All other last-column bits are redundant. -/
theorem fringe_ok (p f : Nat) :
    cover graph (fringe f p) f = cover graph p f := by
  apply Chain.ext
  intro i
  simp only [fringe,cover,hor,hdiff,hzero]
  grind

theorem update_edge {p : Nat} {xs ys : List Nat} :
    Update f (fringe f p) (f::xs) ys ↔ Update f p (f::xs) ys := by
  cases ys with
  | nil => exact Iff.rfl
  | cons y ys => simp only [Update,need,fringe_ok]

def Case (a : Machine) (f w : Nat) := ∃ b,
  Checked a f w b b ∧ b.get 0 = first a f w

theorem complete (hs : Sink a) {xs : List Nat} (v : Valid (f::xs))
    (hc : Case a f (fringe f (back f xs))) :
    a.yes 0 (f::xs) ↔ ¬ ∃ ys, Turn (f::xs) ys ∧ a.yes 0 ys := by
  obtain ⟨b,h,e⟩ := hc
  have k := h.get 0
  rw [e] at k
  have sz := v.2.1
  have lim := v.2.2
  simp only [back,cuts] at lim
  have g := sound hs h k (xs:=xs) (fun t ht => sz _ (List.mem_cons_of_mem _ ht))
    (by simp only [first,step,Nat.zero_add]; omega) rfl
  change a.yes (first a f (fringe f (back f xs))).i xs ↔ _
  rw [g,first,← possible_cons 0 hs (sz _ List.mem_cons_self)]
  simp only [possible,init,List.not_mem_nil,false_and,exists_false,or_false,strict,
    update_edge,Turn,List.headD_cons,back]
  grind

end Circular
