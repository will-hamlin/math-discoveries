import Zykov.Complement
import Zykov.Cuts

/-! The triangle-free degree bound at odd order. If 5d > 2n, then two
neighborhoods with any common vertex have more than d/2 common vertices.
Fixing one neighborhood now yields a bipartition. -/

namespace Zykov
open Finset
variable {V : Type*} {A : Mat V} {d : ℤ} {W : Finset V}

def neighbors (A : Mat V) (W : Finset V) (u : V) := W.filter fun v => A u v = 1

lemma nbr_count (h : Mask A) (r : restricted A W d) {u : V} (hu : u ∈ W) :
    ((neighbors A W u).card : ℤ) = d := by
  rw [← r u hu,neighbors,← sum_boole]
  refine sum_congr rfl fun v _ => ?_
  have := h.bit u v
  split <;> omega

lemma disjoint_neighbors (tri : triangleFree A W) {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) (e : A u v = 1) :
    Disjoint (neighbors A W u) (neighbors A W v) := by
  refine disjoint_left.mpr fun w hw hw' => ?_
  exact tri _ hu _ hv _ (mem_filter.mp hw).1 e (mem_filter.mp hw).2 (mem_filter.mp hw').2

variable [DecidableEq V]

lemma many_common (h : Mask A) (tri : triangleFree A W) (reg : restricted A W d)
    {x u : V} (hx : x ∈ W) (hu : u ∈ W)
    (meets : (neighbors A W x ∩ neighbors A W u).Nonempty) :
    3*d-W.card ≤ ((neighbors A W x ∩ neighbors A W u).card : ℤ) := by
  obtain ⟨z,hz⟩ := meets
  obtain ⟨xz,uz⟩ := mem_inter.mp hz
  obtain ⟨zw,ex⟩ := mem_filter.mp xz
  have eu := (mem_filter.mp uz).2
  have dj₁ := disjoint_neighbors tri hx zw ex
  have dj₂ := disjoint_neighbors tri hu zw eu
  have dj : Disjoint (neighbors A W x ∪ neighbors A W u) (neighbors A W z) :=
    disjoint_union_left.mpr ⟨dj₁,dj₂⟩
  have sub : (neighbors A W x ∪ neighbors A W u) ∪ neighbors A W z ⊆ W :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have a := card_le_card sub
  rw [card_union_of_disjoint dj] at a
  have := card_union_add_card_inter (neighbors A W x) (neighbors A W u)
  have := nbr_count h reg hx
  have := nbr_count h reg hu
  have := nbr_count h reg zw
  omega

private lemma sides (h : Mask A) (tri : triangleFree A W) (reg : restricted A W d)
    {x : V} (hx : x ∈ W) (gt : 2*(W.card : ℤ) < 5*d) :
    let P := fun v => (neighbors A W x ∩ neighbors A W v).Nonempty
    ∀ u ∈ W, ∀ v ∈ W, A u v = 1 → (P u ↔ ¬P v) := by
  intro P u hu v hv e
  have dj := disjoint_neighbors tri hu hv e
  have cx := nbr_count h reg hx
  have cu := nbr_count h reg hu
  have cv := nbr_count h reg hv
  constructor
  · intro pu pv
    have lu := many_common h tri reg hx hu pu
    have lv := many_common h tri reg hx hv pv
    have sep : Disjoint (neighbors A W x ∩ neighbors A W u)
        (neighbors A W x ∩ neighbors A W v) :=
      Disjoint.mono inter_subset_right inter_subset_right dj
    have le := card_le_card (union_subset
      (show neighbors A W x ∩ neighbors A W u ⊆ neighbors A W x from inter_subset_left)
      (show neighbors A W x ∩ neighbors A W v ⊆ neighbors A W x from inter_subset_left))
    rw [card_union_of_disjoint sep] at le
    omega
  · intro pv
    by_contra pu
    have sep : Disjoint (neighbors A W x) (neighbors A W u ∪ neighbors A W v) := by
      apply disjoint_union_right.mpr
      exact ⟨disjoint_left.mpr fun z hz hu => pu ⟨z,mem_inter.mpr ⟨hz,hu⟩⟩,
        disjoint_left.mpr fun z hz hv => pv ⟨z,mem_inter.mpr ⟨hz,hv⟩⟩⟩
    have sub : neighbors A W x ∪ (neighbors A W u ∪ neighbors A W v) ⊆ W :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have le := card_le_card sub
    rw [card_union_of_disjoint sep,card_union_of_disjoint dj] at le
    omega

omit [DecidableEq V] in
lemma bipartite_even (h : Mask A) (reg : restricted A W d)
    (pos : 0 < d) (P : V → Prop)
    (sides : ∀ u ∈ W, ∀ v ∈ W, A u v = 1 → (P u ↔ ¬P v)) :
    (W.card : ℤ) % 2 = 0 := by
  classical
  let L := W.filter P
  let R := W.filter fun u => ¬ P u
  have left : box A L R = L.card * d := by
    calc
      _ = ∑ _ ∈ L, d := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨hw,hp⟩ := mem_filter.mp hu
        rw [← reg u hw]
        refine sum_filter_of_ne fun v hv a => ?_
        exact (sides u hw v hv (by have := h.bit u v; omega)).mp hp
      _ = _ := by simp
  have right : box A R L = R.card * d := by
    calc
      _ = ∑ _ ∈ R, d := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨hw,hp⟩ := mem_filter.mp hu
        rw [← reg u hw]
        refine sum_filter_of_ne fun v hv a => ?_
        exact (sides v hv u hw (by rw [h.flip]; have := h.bit u v; omega)).mpr hp
      _ = _ := by simp
  rw [box_flip h.flip,left] at right
  have eq := mul_right_cancel₀ pos.ne' right
  have := card_filter_add_card_filter_not (s := W) P
  unfold L R at eq
  omega

/-- At odd order an r-regular triangle-free graph has 5r ≤ 2n. -/
theorem triangle_bound (h : Mask A) (reg : restricted A W d)
    (tri : triangleFree A W) (odd : (W.card : ℤ) % 2 ≠ 0) :
    5*d ≤ 2*(W.card : ℤ) := by
  by_contra! gt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
  exact odd (bipartite_even h reg (by omega) _ (sides h tri reg hx gt))

end Zykov
