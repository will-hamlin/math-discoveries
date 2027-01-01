import Ten

/-! A complete classification in the region q+r < p+10, once p ≥ 64.
The first component of each pair is p-q and the second is r. -/

namespace Chomp.Gate

def choices : List (Nat × Nat) :=
  [(1,0),(2,2),(4,5),(5,7),(6,9),(7,11),(9,14),(11,17),
   (12,19),(14,22),(15,24)]

theorem size : choices.length = 11 ∧ choices.Nodup := by decide +kernel

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {p q r : Nat}

theorem complete_history (hr : r < 25)
    (l : 41 ≤ p) (u : p < 41 + b r) :
    ∃ t, r ≤ t ∧ t < 41 ∧ f t r = p := by
  have ok : allLt (fun i => allLt (fun a =>
    (mask (fun j => grid41 (i+j) i) (41-i)).testBit (41+a)) (b i)) 25 = true := by decide +kernel
  have h := (allLt_iff _ _).mp ((allLt_iff _ _).mp ok r hr) (p-41) (by omega)
  rw [show 41+(p-41)=p by omega] at h
  obtain ⟨j,hj,eq⟩ := mask_iff.mp h
  exact ⟨r+j,by omega,by omega,(table_sound certified41 (by omega) (by omega :
    r ≤ r+j)).trans eq⟩

theorem positive_live (hr : r < 25) (hb : 0 < b r) : 41 ≤ f 40 r := by
  have ok : allLt (fun i => decide (0 < b i → 41 ≤ grid41 40 i)) 25 = true := by
    decide +kernel
  rw [table_sound certified41 (by decide) (by omega)]
  exact of_decide_eq_true ((allLt_iff _ _).mp ok _ hr) hb

/-- Once the next b(r) labels are in the history, none can be used
again. The upper bound leaves exactly one choice. -/
theorem affine (hr : r < 25) (hb : 0 < b r) (hq : 41 ≤ q) :
    f q r = q + b r := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    have up := envelope certified41 cert hq (show r ≤ q by omega)
    rw [budget,if_pos (by omega)] at up
    have prev : q ≤ f (q-1) r := by
      by_cases hit : q = 41
      · subst q; exact positive_live hr hb
      have e := ih (q-1) (by omega) (by omega)
      omega
    have base : q ≤ f q r := by
      apply Nat.le_of_not_lt
      intro l
      have now := frozen (show r ≤ q by omega) (by omega)
      have := freeze now (show f q r ≤ q-1 by omega)
      omega
    by_cases v : f q r < q + b r
    · by_cases old : f q r < 41 + b r
      · obtain ⟨t,rt,lt,e⟩ := complete_history hr (by omega) old
        exact False.elim (row_distinct rt (by omega : t < q) base rfl e)
      have a := ih (f q r - b r) (by omega) (by omega)
      exact False.elim (row_distinct (by omega : r ≤ f q r - b r)
        (by omega : f q r - b r < q) base rfl (by omega))
    omega

theorem early_low (hr : r < 25) (rq : r ≤ q) (hq : q < 41) : f q r < 64 := by
  have ok : allLt (fun i => allLt (fun j =>
    decide (j < 25 → grid41 i j < 64)) (i+1)) 41 = true := by decide +kernel
  rw [table_sound certified41 hq rq]
  exact of_decide_eq_true ((allLt_iff _ _).mp ((allLt_iff _ _).mp ok _ hq) _ (by omega)) hr

theorem zero_frozen (hr : r < 25) (hb : b r = 0) (hq : 41 ≤ q) : f q r < 41 := by
  rcases (initial certified41 cert (by omega : r < 41)).2.2 with v | z
  · have a := frozen (by omega : r ≤ 41-1) (show f (41-1) r ≤ 41-1 by omega)
    rw [freeze a (by omega : f (41-1) r ≤ q)]
    exact v
  have := z.1
  omega

theorem offset_list (hr : r < 25) (hb : 0 < b r) : (b r,r) ∈ choices := by
  have ok : allLt (fun i => decide (0 < b i → (b i,i) ∈ choices)) 25 = true := by
    decide +kernel
  exact of_decide_eq_true ((allLt_iff _ _).mp ok _ hr) hb

theorem listed {a : Nat} (h : (a,r) ∈ choices) :
    r < 25 ∧ a = b r ∧ 0 < b r ∧ a ≤ 15 ∧ r < a+10 := by
  simp only [choices, List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel

theorem classification (hp : 64 ≤ p) (qp : q ≤ p) :
    (r ≤ q ∧ q+r < p+10 ∧ Losing p q r) ↔ (p-q,r) ∈ choices := by
  constructor
  · rintro ⟨rq,near,lost⟩
    have hr : r < 25 := by
      apply Nat.lt_of_not_le
      intro bad
      have := top_bound lost bad rq qp (.inr hp)
      omega
    have eq := (losing_iff (by omega) qp rq).mp lost
    have hq : 41 ≤ q := by
      by_cases e : q < 41
      · have := early_low hr rq e
        omega
      omega
    have hb : 0 < b r := by
      by_cases e : b r = 0
      · have := zero_frozen hr e hq
        omega
      omega
    have := affine hr hb hq
    rw [show p-q = b r by omega]
    exact offset_list hr hb
  · intro h
    obtain ⟨hr,e,hb,small,lo⟩ := listed h
    have hq : 41 ≤ q := by omega
    have a := affine hr hb hq
    exact ⟨by omega,by omega,board (by omega) qp (by omega)⟩

/-- In terms of the actual row lengths, the qualifying boards are
eleven distinct pairs (q,r), for every top length p from 64 on. -/
def boards (p : Nat) := choices.map (fun z => (p-z.1,z.2))

theorem distinct_of_snd {xs : List (Nat × Nat)} (h : (xs.map Prod.snd).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 (List.mem_map.mpr ⟨x,e,rfl⟩),ih h.2⟩

theorem exactly_eleven (hp : 64 ≤ p) :
    (boards p).Nodup ∧ (boards p).length = 11 ∧
    ∀ q r, (q,r) ∈ boards p ↔ q ≤ p ∧ r ≤ q ∧ q+r < p+10 ∧ Losing p q r := by
  have dist : (choices.map Prod.snd).Nodup := by decide +kernel
  have e : ((boards p).map Prod.snd).Nodup := by
    rw [boards,List.map_map]
    exact dist
  refine ⟨distinct_of_snd e, by rw [boards,List.length_map]; rfl,?_⟩
  intro q r
  rw [boards,List.mem_map]
  constructor
  · rintro ⟨⟨a,s⟩,h,h'⟩
    obtain ⟨eq,rfl⟩ := Prod.mk.inj h'
    change p-a = q at eq
    have ub := (listed h).2.2.2.1
    have qp : q ≤ p := by omega
    refine ⟨qp,(classification hp qp).mpr ?_⟩
    rw [show p-q = a by omega]
    exact h
  · rintro ⟨qp,h⟩
    exact ⟨(p-q,r),(classification hp qp).mp h,Prod.ext (by dsimp; omega) rfl⟩

theorem sharp :
    (36,36) ∉ boards 63 ∧ 36+36 < 63+10 ∧ Losing 63 36 36 ∧
    Losing 64 49 24 ∧ 64+10 > 49+24 := by
  refine ⟨by decide +kernel,by decide,border_examples.1,?_,by decide⟩
  exact ((classification (by decide : 64 ≤ 64) (by decide : 49 ≤ 64) (r:=24)).mpr
    (by decide +kernel)).2.2

end Chomp.Gate
