import Cazenave.Chain
import Cazenave.RadiusOrder

/-! Path and distance-level properties used in all degree ranges. -/
namespace RadiusGap
open SimpleGraph Finset DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type*}

structure Frame (G : SimpleGraph V) (P : Finset V) (l : V → ℤ) (a b : V) : Prop where
  path : ∃ k, Spine G P P k a b
  step : ∀ u v, G.Adj u v → Close 1 (l u) (l v)
  level : ∀ j, (P.filter fun u ↦ l u = j).card ≤ 2
  hits : ∀ v, deg G P v ≤ 4
  remote : ∃ v ∉ P, ∀ i ∈ nbr G P v, i = a ∨ i = b

variable {G : SimpleGraph V} {P : Finset V} {c : V} {p q : ℕ → V} {r s : ℕ}

private def level (G : SimpleGraph V) (c v : V) : ℤ := (G.dist c v:ℤ)

private def Covered (G : SimpleGraph V) (c : V) (p q : ℕ → V) (r s : ℕ) (P : Finset V) :=
  ∀ v ∈ P, (G.dist c v ≤ r ∧ p (G.dist c v) = v) ∨
           (G.dist c v ≤ s ∧ q (G.dist c v) = v)

namespace Covered
variable (hv : Covered G c p q r s P)
include hv

theorem at_most_two (j : ℤ) : (P.filter fun u ↦ level G c u = j).card ≤ 2 := by
  have hsub : P.filter (fun u ↦ level G c u = j) ⊆ {p j.toNat,q j.toNat} := by
    intro v h
    obtain ⟨hvp,he⟩ := mem_filter.mp h
    rw [← he]
    simp only [level,Int.toNat_natCast,mem_insert,mem_singleton]
    exact (hv _ hvp).imp (fun x ↦ x.2.symm) (fun x ↦ x.2.symm)
  have hh := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_singleton] at hh
  exact hh

theorem at_most_four (arms : Arms G c p q r s) (v : V) : deg G P v ≤ 4 := by
  let T := (nbr G P v).erase (p 1)
  have he (u : V) (h : u ∈ T) :
      (G.dist c u ≤ r ∧ p (G.dist c u) = u) ∨ (G.dist c u ≤ s ∧ q (G.dist c u) = u) :=
    hv u (mem_nbr.mp (mem_erase.mp h).2).1
  have same {u w : V} (hu : u ∈ T) (hw : w ∈ T) (hd : G.dist c u = G.dist c w)
      (hi : G.dist c u ≤ r ∧ p (G.dist c u) = u)
      (hj : G.dist c w ≤ s ∧ q (G.dist c w) = w) : u = w := by
    have e := arms.contacts hi.1 hj.1 (v:=v)
      (by rw [hi.2]; exact (mem_nbr.mp (mem_erase.mp hu).2).2)
      (by rw [hj.2]; exact (mem_nbr.mp (mem_erase.mp hw).2).2) hd
    rcases e with e|e
    · have a := hi.2
      have b := hj.2
      rw [e,arms.left.start] at a
      rw [← hd,e,arms.right.start] at b
      exact a.symm.trans b
    · exact ((mem_erase.mp hu).1 (by rw [← e,hi.2])).elim
  have hinj : Set.InjOn (level G c) T := by
    intro u hu w hw hd
    have hd' : G.dist c u = G.dist c w := by unfold level at hd; exact_mod_cast hd
    rcases he u hu with ha|ha <;> rcases he w hw with hb|hb
    · exact ha.2.symm.trans ((congrArg p hd').trans hb.2)
    · exact same hu hw hd' ha hb
    · exact (same hw hu hd'.symm hb ha).symm
    · exact ha.2.symm.trans ((congrArg q hd').trans hb.2)
  have hsub : T.image (level G c) ⊆ Icc (level G c v-1) (level G c v+1) := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    have h := DiameterGap.level_step (a:=c) (mem_nbr.mp (mem_erase.mp hu).2).2
    unfold level
    unfold Close at h
    exact mem_Icc.mpr (by constructor <;> omega)
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj,Int.card_Icc] at h
  have h2 : (nbr G P v).card ≤ T.card+1 := by
    have ht : nbr G P v ⊆ insert (p 1) T :=
      fun u hu ↦ mem_insert.mpr (or_iff_not_imp_left.mpr fun h ↦ mem_erase.mpr ⟨h,hu⟩)
    exact (card_le_card ht).trans (card_insert_le _ _)
  unfold deg
  exact_mod_cast (show (nbr G P v).card ≤ 4 by omega)

end Covered

private theorem along {f : ℕ → V} {n : ℕ} (hc : G.Connected) (ch : Chain G n f)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    G.dist (f i) (f j) ≤ (i-j)+(j-i) := by
  have h1 (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : G.dist (f a) (f b) ≤ b-a := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have hstep : G.dist (f b) (f (b+1)) = 1 :=
        dist_eq_one_iff_adj.mpr ((ch.links b (by omega) _ hb).mpr (Or.inr rfl))
      apply le_trans (hc.dist_triangle (v:=f b))
      have := ih (by omega)
      omega
  rcases le_total i j with h|h
  · exact (h1 _ _ h hj).trans (by omega)
  · rw [SimpleGraph.dist_comm]
    exact (h1 _ _ h hi).trans (by omega)

private theorem remote {f : ℕ → V} (hc : G.Connected) (hw : Wide G r) (hr : 3 ≤ r)
    (ch : Chain G (2*r-2) f) :
    ∃ v ∉ points f (2*r-2), ∀ i ∈ nbr G (points f (2*r-2)) v, i=f 0 ∨ i=f (2*r-2) := by
  obtain ⟨v,hv⟩ := hw (f (r-1))
  refine ⟨v,?_,?_⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := in_points.mp h
    have := along hc ch (r-1) _ (by omega) hi
    omega
  · intro u hu
    obtain ⟨h,e⟩ := mem_nbr.mp hu
    obtain ⟨i,hi,rfl⟩ := in_points.mp h
    have h1 := along hc ch (r-1) _ (by omega) hi
    have ht : G.dist (f (r-1)) v ≤ G.dist (f (r-1)) (f i) + G.dist (f i) v :=
      hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.symm] at ht
    exact (show i=0 ∨ i=2*r-2 by omega).imp (congrArg f) (congrArg f)

theorem frame (hc : G.Connected) (hw : Wide G r) (hr : 3 ≤ r) [Fintype V] :
    ∃ P l a b, Frame G P l a b ∧ P.card = 2*r-1 := by
  obtain ⟨c,p,q,s,hp,hq,hs,hf⟩ := two_rays hc hw hr
  have ha : Arms G c p q r s := ⟨hc,hr,hp,hq,hs,hf⟩
  obtain ⟨f,ch,hcover⟩ := ha.chain
  have cover : Covered G c p q r s (points f (2*r-2)) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := in_points.mp hv
    rcases hcover _ hi with ⟨j,hj,he⟩|⟨j,hj,he⟩
    · left; rw [he,hp.level _ hj]; exact ⟨hj,rfl⟩
    · right; rw [he,hq.level _ hj]; exact ⟨hj,rfl⟩
  refine ⟨_,level G c,_,_,⟨ch.path (by omega),fun _ _ he ↦ level_step he,
    cover.at_most_two,cover.at_most_four ha,remote hc hw hr ch⟩,?_⟩
  rw [ch.count]
  omega

#print axioms frame
end
end RadiusGap
