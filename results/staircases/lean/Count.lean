import Pairs

namespace Stairs
open Finset
open scoped Classical

abbrev Arcs (q r : ℕ) (P : Rows → Rows → Prop) :=
  {p : Level q r × Level q r // P p.1.val p.2.val}

abbrev Choices (c : Finset (Finset ℕ)) := Σ s : c, ↥(pairs s.val)

/-- For each union, count the ordered pairs of corners it contributes. -/
theorem card_choices {n d : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll n c)
    (hn : 2 ≤ n) (hd : d + (n + (n-2) + (n-2)) = n*n) :
    Nat.card (Choices c) = c.card*d := by
  unfold Choices
  rw [Nat.card_sigma]
  have t (s : c) : Nat.card ↥(pairs s.val) = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.add_right_cancel ((pairs_count ((hc s.val).mp s.property) hn).trans hd.symm)
  simp_rw [t]
  rw [sum_const,card_univ,Fintype.card_coe]
  exact Nat.nsmul_eq_mul _ _

noncomputable def makeArc {q r : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) (u : Choices c) : Arcs q r exceptional := by
  let s := u.1.val
  let i := u.2.val.1
  let j := u.2.val.2
  have hm : Minimal (r+1) s := (hc s).mp u.1.property
  have hp : Apart s i j := mem_pairs.mp u.2.property
  exact ⟨(⟨cut s i, cut_vertex hm hp.1 h⟩, ⟨cut s j,cut_vertex hm hp.2.1 h⟩),
    exception_of_union hm hp⟩

theorem arc_bijection {q r : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) : Function.Bijective (makeArc hc h) := by
  constructor
  · rintro ⟨⟨s,hs⟩,⟨⟨i,j⟩,hij⟩⟩ ⟨⟨t,ht⟩,⟨⟨a,b⟩,hab⟩⟩ e
    have h1 : cut s i = cut t a := congrArg (fun x => x.val.1.val) e
    have h2 : cut s j = cut t b := congrArg (fun x => x.val.2.val) e
    obtain ⟨rfl,rfl,rfl⟩ := cut_unique (mem_pairs.mp hij) (mem_pairs.mp hab) h1 h2
    rfl
  · rintro ⟨⟨x,y⟩,he⟩
    have hx := room_level (show q < floorCost (r+1) by omega) x
    obtain ⟨s,i,j,hm,hp,h1,h2⟩ := (union_of_exception hx
      (x.property.2.trans y.property.2.symm) he).2
    rw [x.property.2] at hm
    refine ⟨⟨⟨s,(hc s).mpr hm⟩,⟨(i,j),mem_pairs.mpr hp⟩⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)

theorem card_exceptional {q r d : ℕ} {c : Finset (Finset ℕ)} (hc : listsAll (r+1) c)
    (h : q+1 = floorCost (r+1)) (hr : 1 ≤ r)
    (hd : d + (r+1 + (r+1-2) + (r+1-2)) = (r+1)*(r+1)) :
    Nat.card (Arcs q r exceptional) = c.card*d := by
  have eq := Nat.card_congr (Equiv.ofBijective _ (arc_bijection hc h))
  exact eq.symm.trans (card_choices hc (by omega) hd)

theorem regular_count {q r : ℕ} (hq : q < floorCost (r+1)) :
    Nat.card (Arcs q r regular) = Nat.card (Arcs (q+r+2) (r+2) adjacent) := by
  let f := growEquiv hq
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr f f) ?_
  rintro ⟨x,y⟩
  change regular x.val y.val ↔ adjacent (grow x.val) (grow y.val)
  have hr := room_level hq x
  have ht := room_level hq y
  have he := x.property.2.trans y.property.2.symm
  have hi : Interior (grow x.val) := by
    unfold Interior
    rw [size_grow,score_grow hr,x.property.1,x.property.2]
    exact shift_interior hq
  rw [interior_regular hi (by rw [score_grow hr,score_grow ht,he]),regular_grow hr ht he]

theorem split_count {q r : ℕ} (hq : q < floorCost (r+1)) :
    Nat.card (Arcs q r adjacent) =
    Nat.card (Arcs q r regular) + Nat.card (Arcs q r exceptional) := by
  let _ : Finite (Level q r) := finite_level q r
  let u : Set (Level q r × Level q r) := {p | regular p.1.val p.2.val}
  let v : Set (Level q r × Level q r) := {p | exceptional p.1.val p.2.val}
  have dis : Disjoint u v := Set.disjoint_left.mpr (fun _ h1 h2 => exclusive h1 h2)
  have eq : Arcs q r adjacent ≃ ↥(u ∪ v) :=
    Equiv.subtypeEquivRight fun p => split_edge (room_level hq p.1)
  have h := Nat.card_congr (eq.trans (Equiv.Set.union dis))
  rw [Nat.card_sum] at h
  exact h

/-- The general difference formula at the very last size before a new score. -/
theorem edge_step {q r e : ℕ} (h : q+1 = floorCost (r+1))
    (he : Nat.card (Arcs q r exceptional) = 2*e) :
    Nat.card (Arcs q r adjacent) / 2 =
      Nat.card (Arcs (q+r+2) (r+2) adjacent) / 2 + e := by
  have hq : q < floorCost (r+1) := by omega
  rw [split_count hq,regular_count hq,he]
  omega

end Stairs

