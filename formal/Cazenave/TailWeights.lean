import Cazenave.TailGraph
import Cazenave.TailQuestion

/-! Every branch boundary costs at most 1/q in the unordered index,
including the innermost boundary where the full clique supplies the degree. -/
namespace CliqueTails
open SimpleGraph Finset Real RandicGap DiameterQuestion
open scoped Classical
noncomputable section

variable {q m : ℕ} {x y : Point q m} {i : Cut m}

theorem at_anchor {b : Bool} (hx : x.1 = anchor m b) : x ∈ center q m := by
  cases b <;> simp [center,hx]

theorem off_center (hx : x ∈ lower q i) : x ∉ center q m := by
  have hne : i.2.castSucc ≠ Fin.last (m+1) := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  simp [center,in_zone.mp hx,anchor,hne]

theorem toward_edge (hx : x ∈ lower q i) (hy : y ∈ upper q i) : (tails q m).Adj x y :=
  Or.inr ⟨i, Or.inl ⟨hx,hy⟩⟩

theorem lower_degree (hx : x ∈ lower q i) :
    sizes q (i.2.val+1) ≤ (nbr (tails q m) univ x).card := by
  rw [← upper_card q i]
  apply card_le_card
  intro y hy
  exact mem_nbr.mpr ⟨mem_univ _,toward_edge hx hy⟩

theorem upper_degree (hq : 2 ≤ q) (hy : y ∈ upper q i) :
    sizes q (i.2.val+2) ≤ (nbr (tails q m) univ y).card := by
  by_cases hi : i.2.val = m
  · have hc : y ∈ center q m := by
      apply at_anchor (b:=i.1)
      rw [in_zone.mp hy,anchor]
      congr 2
      exact Fin.ext (by simp [hi])
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (lower q i).card from
      by rw [lower_card]; exact size_pos hq _)
    have hr : x ∉ (center q m).erase y := fun h ↦ off_center hx (mem_erase.mp h).2
    have hsub : insert x ((center q m).erase y) ⊆ nbr (tails q m) univ y := by
      refine insert_subset (mem_nbr.mpr ⟨mem_univ _,(toward_edge hx hy).symm⟩)
        (inside (dense q m) hc)
    have ht := card_le_card hsub
    rw [card_insert_of_notMem hr,card_erase_of_mem hc,center_card hq] at ht
    rw [hi]
    have := size_pos hq (m+2)
    omega
  · let j : Cut m := (i.1,⟨i.2.val+1,by omega⟩)
    have he : y ∈ lower q j := by
      apply in_zone.mpr
      rw [in_zone.mp hy]
      rfl
    exact lower_degree he

theorem boundary_degrees (hq : 2 ≤ q) (hx : x ∈ lower q i) (hy : y ∈ upper q i) :
    ((q:ℝ)*(lower q i).card*(upper q i).card)^2 ≤
      deg (tails q m) univ x * deg (tails q m) univ y := by
  rw [lower_card,upper_card]
  unfold deg
  have h : (q*sizes q i.2.val*sizes q (i.2.val+1))^2 ≤
      (nbr (tails q m) univ x).card * (nbr (tails q m) univ y).card := by
    refine le_trans ?_ (Nat.mul_le_mul (lower_degree hx) (upper_degree hq hy))
    rw [sizes]
    exact le_of_eq (by ring)
  exact_mod_cast h

theorem small_gap (hq : 2 ≤ q) (m : ℕ) [Nontrivial (Point q m)] :
    TailQuestion.gap (tails q m) ≤ 1 + 4*(m+1:ℝ)/q := by
  have H := block_certificate (dense q m) (has_center hq m) (lower q) (upper q)
    (fun _ _ h ↦ h.imp_left And.right)
    (show (0:ℝ)<q by exact_mod_cast (show 0 < q by omega))
    (fun _ _ hx _ hy ↦ boundary_degrees hq hx hy)
  unfold TailQuestion.gap
  simp [Cut] at H
  rw [← mul_assoc (2:ℝ),show (2:ℝ)*2=4 by norm_num] at H
  linarith only [H]

#print axioms boundary_degrees
#print axioms small_gap
end
end CliqueTails
