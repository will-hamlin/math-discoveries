import Cazenave.Sieve
import Cazenave.Equality
import Mathlib.Data.Fin.Tuple.Sort

/-! Coverage of the finite enumeration. Sort one neighbourhood, then encode
each remaining unordered pair in its own bit. -/
namespace RandicGap.Removal.Sieve
open SimpleGraph Finset RankQuestion
noncomputable section

theorem tri_succ (a : ℕ) : tri (a+1) = tri a + a := by
  have he : (a+1)*a = a*(a-1)+2*a := by
    cases a with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  unfold tri
  rw [Nat.add_sub_cancel,he,Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem below {a b c : ℕ} (h : b < a) (ha : a < c) : tri a + b < tri c := by
  have hm : Monotone tri := monotone_nat_of_le_succ fun i ↦ by rw [tri_succ]; omega
  exact lt_of_lt_of_le (by rw [tri_succ]; omega : tri a + b < tri (a+1)) (hm ha)

private theorem unique {a b c d : ℕ} (h : b < a) (h' : d < c) (he : tri a+b = tri c+d) :
    a=c ∧ b=d := by
  rcases lt_trichotomy a c with hlt|rfl|hgt
  · have := below h hlt
    omega
  · omega
  · have := below h' hgt
    omega

private theorem bits (t : ℕ) (P : ℕ → Prop) :
    ∃ g < 2^t, ∀ i < t, g / 2^i % 2 = 1 ↔ P i := by
  classical
  induction t generalizing P with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ t ih =>
    obtain ⟨g,hg,h⟩ := ih (fun i ↦ P (i+1))
    let b := if P 0 then 1 else 0
    have hb : b < 2 := by unfold b; split <;> decide
    refine ⟨b+2*g,by rw [Nat.pow_succ]; omega,?_⟩
    rintro (_|i) hi
    · rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
      simp [b]
    · rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 2),
          Nat.div_eq_of_lt hb,zero_add]
      exact h i (by omega)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n k g : ℕ}

def Represents (e : Fin n ≃ V) (k g : ℕ) : Prop :=
  ∀ i j : Fin n, adj n k g i j = true ↔ G.Adj (e i) (e j)

private theorem swap (n k g i j : ℕ) : adj n k g i j = adj n k g j i := by
  simp only [adj,max_comm i j,min_comm i j,bne_comm]

variable [DecidableEq V]

theorem encode (e₀ : Fin n ≃ V) (z : V) :
    ∃ (e : Fin n ≃ V) (g : ℕ), g < 2^tri (n-1) ∧ Represents G e (G.degree z) g ∧
      ∀ i : Fin n, i.val = n-1 → e i = z := by
  let color := fun v ↦ if v=z then 2 else if G.Adj z v then 0 else 1
  let e := (Tuple.sort (color ∘ e₀)).trans e₀
  have hm : Monotone (color ∘ e) := Tuple.monotone_sort (color ∘ e₀)
  have hl (i : Fin n) (h : i.val = n-1) : e i = z := by
    have hu (j : Fin n) : j ≤ i := by omega
    have ht : color z ≤ color (e i) := by simpa using hm (hu (e.symm z))
    by_contra hne
    simp only [color,if_pos rfl,if_neg hne] at ht
    split at ht <;> omega
  have hc (i : Fin n) : (color ∘ e) i < 1 ↔ G.Adj z (e i) := by
    by_cases h : e i = z <;> simp [Function.comp_apply,color,h]
  have hk : (univ.filter (fun i ↦ (color ∘ e) i < 1)).card = G.degree z := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_equiv e (fun i ↦ by simp only [mem_filter,mem_univ,true_and,mem_neighborFinset,hc])
  have head (i : Fin n) : i.val < G.degree z ↔ G.Adj z (e i) := by
    rw [← hk,Tuple.lt_card_lt_iff_apply_lt_of_monotone hm,hc]
  let P := fun t ↦ ∃ i j : Fin n, i.val < j.val ∧ tri j.val + i.val = t ∧ G.Adj (e i) (e j)
  obtain ⟨g,hg,hs⟩ := bits (tri (n-1)) P
  refine ⟨e,g,hg,?_,hl⟩
  have left (i j : Fin n) (h : i.val < j.val) :
      adj n (G.degree z) g i j = true ↔ G.Adj (e i) (e j) := by
    simp only [adj,max_eq_right h.le,min_eq_left h.le,bne_iff_ne,Bool.and_eq_true]
    rw [and_iff_right h.ne]
    by_cases ht : j.val = n-1
    · rw [if_pos ht,decide_eq_true_iff,head,hl j ht,G.adj_comm]
    rw [if_neg ht,decide_eq_true_iff,hs _ (below h (by omega))]
    constructor
    · rintro ⟨a,b,hab,he,ha⟩
      obtain ⟨hb,ha'⟩ := unique hab h he
      rwa [Fin.ext hb,Fin.ext ha'] at ha
    · exact fun ha ↦ ⟨i,j,h,rfl,ha⟩
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact left i j h
  · simp [adj]
  · rw [swap,G.adj_comm (e i) (e j)]
    exact left j i h

variable [Nontrivial V]

/-- If all vertices except z had at most one neighbour, a walk ending at z
could never leave its closed neighbourhood. -/
theorem high_outside (hc : G.Connected) (hn : ¬star G) (z : V) :
    ∃ v, v ≠ z ∧ 2 ≤ G.degree v := by
  by_contra! h
  have leaf (u v : V) (hu : u ≠ z) (huv : G.Adj u v) (huz : G.Adj u z) : v=z := by
    have hd : (G.neighborFinset u).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      exact Nat.le_of_lt_succ (h u hu)
    exact card_le_one.mp hd v ((G.mem_neighborFinset u v).mpr huv)
      z ((G.mem_neighborFinset u z).mpr huz)
  have near {u v : V} (p : G.Walk u v) (hv : v=z ∨ G.Adj v z) : u=z ∨ G.Adj u z := by
    induction p with
    | nil => exact hv
    | @cons a b c hab _ ih =>
      rcases ih hv with rfl|hb
      · exact Or.inr hab
      · exact Or.inl (leaf b a hb.ne hab.symm hb)
  apply hn
  apply center G hc z
  intro u v huv
  obtain ⟨p⟩ := hc.preconnected u z
  rcases near p (Or.inl rfl) with h|h
  · exact Or.inl h
  · exact Or.inr (leaf u v h.ne huv h)

#print axioms encode
end
end RandicGap.Removal.Sieve
