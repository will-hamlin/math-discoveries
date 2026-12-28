import Cazenave.Spine
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Obtain the level and degree data directly from a distance-realizing walk. -/
namespace DiameterGap
open SimpleGraph Real Finset RandicGap
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)

def vertices := (range (p.length+1)).image p.getVert

theorem mem_vertices {v : V} : v ∈ vertices p ↔ ∃ i ≤ p.length, p.getVert i = v := by
  simp only [vertices,mem_image,mem_range,Nat.lt_succ_iff]

theorem level_step {u v : V} (he : G.Adj u v) :
    Close 1 (G.dist a u) (G.dist a v) := by
  have h := he.diff_dist_adj (u:=a)
  unfold Close
  omega

variable (conn : G.Connected) (shortest : p.length = G.dist a b)
include conn shortest

theorem level_vertex {i : ℕ} (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have hl := SimpleGraph.dist_le (p.take i)
  have hr := SimpleGraph.dist_le (p.drop i)
  have ht : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b :=
    conn.dist_triangle
  rw [Walk.take_length] at hl
  rw [Walk.drop_length] at hr
  omega

theorem distinct {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    p.getVert i = p.getVert j ↔ i=j := by
  constructor
  · intro h
    rw [← level_vertex p conn shortest hi,← level_vertex p conn shortest hj,h]
  · exact congrArg p.getVert

theorem card_vertices : (vertices p).card = p.length + 1 := by
  have h : Set.InjOn p.getVert (range (p.length+1)) := fun i hi j hj he ↦
    (distinct p conn shortest (Nat.lt_succ_iff.mp (mem_range.mp hi))
      (Nat.lt_succ_iff.mp (mem_range.mp hj))).mp he
  rw [vertices,card_image_of_injOn h,card_range]

theorem adj_indices {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ j=i+1 ∨ i=j+1 := by
  constructor
  · intro h
    have hdiff := h.diff_dist_adj (u:=a)
    rw [level_vertex p conn shortest hi,level_vertex p conn shortest hj] at hdiff
    have hne : i ≠ j := fun e ↦ h.ne (congrArg p.getVert e)
    omega
  · rintro (rfl|rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

private def indexSet (n i : ℕ) : Finset ℕ :=
  if i=0 then {1} else if i=n then {n-1} else {i-1,i+1}

omit conn shortest in
private theorem member {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    j ∈ indexSet n i ↔ j ≤ n ∧ (j=i+1 ∨ i=j+1) := by
  unfold indexSet
  split_ifs <;> simp only [mem_singleton,mem_insert] <;> omega

private theorem along {i : ℕ} (hn : 0 < p.length) (hi : i ≤ p.length) :
    nbr G (vertices p) (p.getVert i) = (indexSet p.length i).image p.getVert := by
  ext v
  rw [mem_nbr, mem_vertices,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hadj⟩
    exact ⟨j,(member hn hi).mpr ⟨hj,(adj_indices p conn shortest hi hj).mp hadj⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hj',h⟩ := (member hn hi).mp hj
    exact ⟨⟨j,hj',rfl⟩,(adj_indices p conn shortest hi hj').mpr h⟩

theorem path_degree {v : V} (hn : 0 < p.length) (hv : v ∈ vertices p) :
    deg G (vertices p) v = if v=a ∨ v=b then 1 else 2 := by
  obtain ⟨i,hi,rfl⟩ := (mem_vertices p).mp hv
  have hinj : Set.InjOn p.getVert (indexSet p.length i) := fun j hj k hk he ↦
    (distinct p conn shortest ((member hn hi).mp hj).1 ((member hn hi).mp hk).1).mp he
  have hl : p.getVert i = a ↔ i=0 := by
    simpa only [Walk.getVert_zero] using distinct p conn shortest hi (Nat.zero_le _)
  have hr : p.getVert i = b ↔ i=p.length := by
    simpa only [Walk.getVert_length] using distinct p conn shortest hi (le_refl _)
  rw [deg,along p conn shortest hn hi,card_image_of_injOn hinj]
  simp only [hl,hr,indexSet]
  by_cases hi0 : i=0
  · simp [hi0]
  by_cases hit : i=p.length
  · simp [hit,hn.ne']
  · have hd : i-1 ≠ i+1 := by omega
    simp [hi0,hit,hd]

theorem from_walk [Fintype V] (hn : 3 ≤ p.length) :
    Spine G univ (vertices p) (fun v ↦ (G.dist a v:ℤ)) a b := by
  refine ⟨subset_univ _,(mem_vertices p).mpr ⟨0,Nat.zero_le _,p.getVert_zero⟩,
    (mem_vertices p).mpr ⟨p.length,le_rfl,p.getVert_length⟩,?_,?_,?_,?_⟩
  · simp only [dist_self]; omega
  · exact fun _ _ _ _ e ↦ level_step e
  · intro v hv w hw he
    obtain ⟨i,hi,rfl⟩ := (mem_vertices p).mp hv
    obtain ⟨j,hj,rfl⟩ := (mem_vertices p).mp hw
    change (G.dist a (p.getVert i):ℤ) = (G.dist a (p.getVert j):ℤ) at he
    have h : G.dist a (p.getVert i) = G.dist a (p.getVert j) := by exact_mod_cast he
    rw [level_vertex p conn shortest hi,level_vertex p conn shortest hj] at h
    exact congrArg p.getVert h
  · exact fun _ hv ↦ path_degree p conn shortest (by omega) hv

theorem two_neighbors [Fintype V] (hn : 2 ≤ p.length) :
    2 ≤ deg G univ (p.getVert 1) := by
  have h₁ : p.getVert 0 ∈ nbr G univ (p.getVert 1) :=
    mem_nbr.mpr ⟨mem_univ _,(p.adj_getVert_succ (show 0 < p.length by omega)).symm⟩
  have h₂ : p.getVert 2 ∈ nbr G univ (p.getVert 1) :=
    mem_nbr.mpr ⟨mem_univ _,p.adj_getVert_succ (by omega)⟩
  exact deg_two_le h₁ h₂ (fun e ↦ (by norm_num : (0:ℕ)≠2)
    ((distinct p conn shortest (Nat.zero_le _) hn).mp e))

#print axioms from_walk
end
end DiameterGap
