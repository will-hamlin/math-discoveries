import Cazenave.Question

/-! A central complete bipartite block and s peripheral ones.
One vertex per peripheral block joins its X side to the central X side. -/
namespace RankBounds
open SimpleGraph Finset Matrix
open scoped Classical
noncomputable section

abbrev Block (s : ℕ) := Option (Fin s)
abbrev Vtx (s k : ℕ) := (Block s × Fin k) ⊕ ((Block s × Fin k) ⊕ Fin s)

variable {s k : ℕ}
def x (i : Block s) (a : Fin k) : Vtx s k := .inl (i,a)
def y (i : Block s) (a : Fin k) : Vtx s k := .inr (.inl (i,a))
def z (j : Fin s) : Vtx s k := .inr (.inr j)

def left (v : Vtx s k) (i : Block s) : Prop :=
  match v with
  | .inl (j,_) => j = i
  | _ => False

def right (v : Vtx s k) (i : Block s) : Prop :=
  match v with
  | .inl _ => False
  | .inr (.inl (j,_)) => j = i
  | .inr (.inr j) => i = none ∨ i = some j

def hub (s k : ℕ) : SimpleGraph (Vtx s k) where
  Adj u v := (∃ i, left u i ∧ right v i) ∨ (∃ i, left v i ∧ right u i)
  symm := by constructor; exact fun _ _ h => Or.symm h
  loopless := by
    constructor
    rintro (⟨i,a⟩ | (⟨i,a⟩ | j)) <;> simp [left,right]

set_option maxHeartbeats 1200000 in
theorem rank_le : ((hub s k).adjMatrix ℝ).rank ≤ 2*(s+1) := by
  let P : Matrix (Vtx s k) (Block s ⊕ Block s) ℝ :=
    fun u t => Sum.elim (fun i => if left u i then 1 else 0)
      (fun i => if right u i then 1 else 0) t
  let Q : Matrix (Block s ⊕ Block s) (Vtx s k) ℝ :=
    fun t v => Sum.elim (fun i => if right v i then 1 else 0)
      (fun i => if left v i then 1 else 0) t
  have factor : (hub s k).adjMatrix ℝ = P * Q := by
    ext u v
    rw [SimpleGraph.adjMatrix_apply,Matrix.mul_apply,Fintype.sum_sum_type]
    rcases u with ⟨i,a⟩ | (⟨i,a⟩ | i) <;>
      rcases v with ⟨j,b⟩ | (⟨j,b⟩ | j) <;>
      simp [P,Q,hub,left,right,ite_mul,mul_ite]
    · cases i <;> simp [ite_mul] <;> congr 1
    · cases i <;> simp
    · cases i <;> simp [ite_mul,eq_comm] <;> congr 1
    · cases j <;> simp
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans
    (P.rank_le_card_width.trans (by simp [Block];omega))

variable [NeZero k]

scoped instance nontrivialVtx : Nontrivial (Vtx s k) :=
  ⟨x none 0, y none 0, by simp [x,y]⟩

theorem near_center (v : Vtx s k) :
    (hub s k).edist (x none 0) v ≤ 3 := by
  have step (i : Block s) (a : Fin k) : (hub s k).edist (x none 0) (x i a) ≤ 2 := by
    have pair : ∃ w, (hub s k).Adj (x none 0) w ∧ (hub s k).Adj w (x i a) := by
      cases i with
      | none => exact ⟨y none 0, by simp [hub,x,y,left,right]⟩
      | some j => exact ⟨z j, by simp [hub,x,z,left,right]⟩
    obtain ⟨w,e,f⟩ := pair
    exact le_trans (SimpleGraph.edist_triangle (v:=w)) (by
      rw [edist_eq_one_iff_adj.mpr e,edist_eq_one_iff_adj.mpr f]; norm_num)
  rcases v with ⟨i,a⟩ | (⟨i,a⟩ | j)
  · exact (step i a).trans (by norm_num)
  · have e : (hub s k).Adj (x i 0) (y i a) := by simp [hub,x,y,left,right]
    exact le_trans (SimpleGraph.edist_triangle (v:=x i 0)) <|
      (add_le_add (step i 0) (edist_eq_one_iff_adj.mpr e).le).trans (by norm_num)
  · have e : (hub s k).Adj (x none 0) (z j) := by simp [hub,x,z,left,right]
    exact (edist_eq_one_iff_adj.mpr e).le.trans (by norm_num)

theorem metric : (hub s k).Connected ∧ (hub s k).diam ≤ 6 := by
  have hr : (hub s k).radius ≤ 3 :=
    radius_le_eccent.trans ((eccent_le_iff (x none 0) _).mpr near_center)
  have hc : (hub s k).Connected :=
    radius_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) hr)
  have hd : (hub s k).ediam ≤ 6 :=
    ediam_le_two_mul_radius.trans ((mul_le_mul_right hr 2).trans (by norm_num))
  exact ⟨hc, by simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hd (by norm_num)⟩

end
end RankBounds
