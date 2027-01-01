import Ranks

/-!
Earlier occurrences and the bounds on source rows. See Liu, Near-rectangular
P-positions, §3, and Single-step decreases, §3.
-/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def sourceOf (p : ℕ) := if h : Outer p then Classical.choose h else 0
def fixedRows (x : ℕ) := (widths x).toFinset.image sourceOf
def hosts (p : ℕ) := (others p).toFinset.image Prod.snd
def I (x : ℕ) := (permanent x).card

variable {p q r s t x y : ℕ}

theorem of_outer (a : Outer p) : Start p (sourceOf p) := by
  rw [sourceOf,dif_pos a]
  exact Classical.choose_spec a

theorem of_start (a : Start p r) : sourceOf p = r :=
  start_unique (of_outer ⟨r,a⟩) a

theorem fixed_mem : r ∈ fixedRows x ↔ ∃ p ≤ x, Start p r := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨⟨_,ub⟩,b⟩ := width_mem.mp hp
    exact ⟨p,by omega,of_outer (outer_iff.mpr b)⟩
  · rintro ⟨p,hp,a⟩
    have := a.1
    exact mem_image.mpr ⟨p,width_mem.mpr ⟨⟨by omega,by omega⟩,outer_iff.mp ⟨r,a⟩⟩,
      of_start a⟩

theorem fixed_card (x : ℕ) : (fixedRows x).card = A x := by
  have inj : Set.InjOn sourceOf ↑(widths x).toFinset := by
    intro p hp y hy e
    have a := of_outer (outer_iff.mpr (width_mem.mp hp).2)
    have b := of_outer (outer_iff.mpr (width_mem.mp hy).2)
    rw [e] at a
    exact start_injective a b
  rw [fixedRows,card_image_of_injOn inj,width_card]
  rfl

theorem past_mem {v : ℕ × ℕ} (h : v ∈ (others p).toFinset) :
    v.1 < p ∧ v.2 ≤ v.1 ∧ f v.1 v.2 = p := by
  obtain ⟨q,r⟩ := v
  rw [List.mem_toFinset,mem_others] at h
  exact ⟨h.1,h.2.1,(losing_iff (by omega) h.1.le h.2.1).mp h.2.2⟩

theorem hosts_mem : r ∈ hosts p ↔ ∃ q < p, r ≤ q ∧ f q r = p := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨v.1, past_mem hv⟩
  · rintro ⟨q,l,u,a⟩
    refine mem_image.mpr ⟨(q,r),?_,rfl⟩
    rw [List.mem_toFinset,mem_others]
    exact ⟨l,u,board u l.le a⟩

theorem hosts_card (a : Start p s) : (hosts p).card = A p := by
  have inj : Set.InjOn (fun z : ℕ × ℕ => z.2) ↑(others p).toFinset := by
    intro u hu v hv e
    change u.2 = v.2 at e
    obtain ⟨l,h,b⟩ := past_mem hu
    obtain ⟨l',h',b'⟩ := past_mem hv
    rw [← e] at h' b'
    rcases lt_trichotomy u.1 v.1 with left | eq | right
    · exact False.elim (row_distinct h left l'.le b' b)
    · exact Prod.ext eq e
    · exact False.elim (row_distinct h' right l.le b b')
  rw [hosts,card_image_of_injOn inj,List.toFinset_card_of_nodup (others_distinct p),
      frequency (outer_iff.mp ⟨s,a⟩)]
  rfl

theorem before (a : Start p s) : hosts p ⊆ range s := by
  intro r h
  obtain ⟨q,l,u,e⟩ := hosts_mem.mp h
  exact mem_range.mpr (host_lt a u l e)

theorem source_upper (a : Start p s) : s+1 ≤ 2*A p := by
  have sub : range s ⊆ hosts p ∪ fixedRows (p-1) := by
    intro r h
    have hr := mem_range.mp h
    have := a.1
    rw [mem_union,hosts_mem,fixed_mem]
    rcases prebook a hr with e | ⟨q,u,l,b⟩
    · exact .inr ⟨_,by omega,frozen (show r ≤ p by omega) e.le⟩
    · exact .inl ⟨q,l,u.le,b⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range,hosts_card a,fixed_card] at h
  have := start_rank a
  omega

/-- The first floor((p+1)/5) starts are too early to have hosted p.
Their rows lie below s because p < D s ≤ 2s+1. -/
theorem source_lower (a : Start p s) : A p + (p+1)/5 ≤ s := by
  have h := (rank_bounds a).2
  obtain ⟨x,_,hx⟩ := rank_available (show (p+1)/5 ≤ A p by omega)
  have d := future_freeze a
  have := row_ceiling s
  have early : ∀ r ∈ fixedRows x, r < s ∧ r ∉ hosts p := by
    intro r hr
    obtain ⟨y,yx,b⟩ := fixed_mem.mp hr
    have i := A_mono yx
    have u := source_upper b
    have v := (rank_bounds b).2
    refine ⟨by omega,?_⟩
    intro bad
    obtain ⟨q,_,rq,eq⟩ := hosts_mem.mp bad
    by_cases e : y ≤ q
    · have := freeze b e
      omega
    have := reach rq
    omega
  have sub : hosts p ∪ fixedRows x ⊆ range s := by
    intro r hr
    rcases mem_union.mp hr with hl | hr
    · exact before a hl
    exact mem_range.mpr (early r hr).1
  have dis : Disjoint (hosts p) (fixedRows x) :=
    disjoint_left.mpr (fun _ hr h => (early _ h).2 hr)
  have cap := card_le_card sub
  rwa [card_union_of_disjoint dis,hosts_card a,fixed_card,hx,card_range] at cap

end
end Chomp.Scale
