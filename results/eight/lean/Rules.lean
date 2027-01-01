import Schedule

/-! Realize a plan as an actual mex recurrence. The z seed entries are
exactly the occupied positions in the first block. At every later step
the greedy choice is either the due slot or its prescribed destination. -/
namespace Mex
open Finset
open scoped Classical
noncomputable section

namespace Nim
variable {p z w L : ℕ}
def exactBand (g : Nim z w p L) :=
    (∃ n, g.ban n (1-(z:ℤ))) ∧ ∃ n, g.ban n ((w:ℤ)-1)
end Nim

namespace Plan
variable {p z w n t y i r j k d : ℕ} {S : Finset ℕ} (a : Plan p z S)

def seed (i : ℕ) :=
  if h : i < z then a.initial.orderEmbOfFin a.count ⟨i,h⟩ else 0

theorem seed_mem (l : i < z) : a.seed i ∈ a.initial := by
  rw [seed,dif_pos l]
  exact orderEmbOfFin_mem _ _ _

theorem seed_inj (l : i < z) (k : j < z) (e : a.seed i = a.seed j) : i=j := by
  rw [seed,seed,dif_pos l,dif_pos k] at e
  exact congrArg Fin.val ((a.initial.orderEmbOfFin a.count).injective e)

theorem seed_onto (h : y ∈ a.initial) : ∃ i < z, a.seed i = y := by
  have sub : (range z).image a.seed ⊆ a.initial := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact a.seed_mem (mem_range.mp hj)
  have inj : Set.InjOn a.seed ↑(range z) :=
    fun _ hi _ hj => a.seed_inj (mem_range.mp hi) (mem_range.mp hj)
  have e := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,card_range];exact a.count.le)
  obtain ⟨j,hj,v⟩ := mem_image.mp (show y ∈ (range z).image a.seed by rwa [e])
  exact ⟨j,mem_range.mp hj,v⟩

def seq (n : ℕ) := if n < z then a.seed n else a.emit (n-z)
def rule (n : ℕ) (u : ℤ) :=
  -(z:ℤ) < u ∧ u+(z:ℤ) < (p:ℤ)+1 ∧
    u+(z:ℤ) ≠ (a.step ((n+p-z)%p) : ℤ)

theorem seq_at (i : ℕ) : a.seq (z+i) = a.emit i := by
  rw [seq,if_neg (by omega),Nat.add_sub_cancel_left]

theorem rule_at (i : ℕ) (v : ℤ) : a.rule (z+i) v ↔
    -(z:ℤ) < v ∧ v+(z:ℤ) < (p:ℤ)+1 ∧ v+(z:ℤ) ≠ (a.step (i%p) : ℤ) := by
  rw [rule,show z+i+p-z=i+p by omega,Nat.add_mod_right]

theorem seq_inj (pos : 0 < p) : Function.Injective a.seq := by
  intro i j e
  unfold seq at e
  split at e <;> split at e
  · next a₀ a₁ => exact a.seed_inj a₀ a₁ e
  · next h _ => exact False.elim (a.emit_out pos _ (e ▸ a.seed_mem h))
  · next _ h => exact False.elim (a.emit_out pos _ (e.symm ▸ a.seed_mem h))
  · have := a.emit_inj pos e;omega

theorem paid (pos : 0 < p) (yes : a.signal t) : ∃ j < z+t, a.seq j = t := by
  by_cases l : t < p
  · have init : t ∈ a.initial := by
      rw [signal,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l] at yes
      exact mem_filter.mpr ⟨mem_range.mpr l,yes⟩
    obtain ⟨j,hj,e⟩ := a.seed_onto init
    exact ⟨j,by omega,by rw [seq,if_pos hj,e]⟩
  obtain ⟨j,hj,e⟩ := a.earlier pos yes (by omega)
  exact ⟨z+j,by omega,by rw [seq_at,e]⟩

theorem legal_seq (l : z ≤ n) : ¬a.rule n ((a.seq n:ℤ)-n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [seq_at,rule_at,emit]
  split
  · unfold land;omega
  · omega

theorem minimal (pos : 0 < p) (l : z ≤ n) (lt : y < a.seq n)
    (empty : ∀ j < n, a.seq j ≠ y) : a.rule n ((y:ℤ)-n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have no : ¬(y ≤ i ∧ a.signal y) := by
    rintro ⟨b,yes⟩
    obtain ⟨j,hj,e⟩ := a.paid pos yes
    exact empty j (by omega) e
  have lo : i ≤ y := by
    by_contra b
    have off : ¬a.signal y := fun h => no ⟨by omega,h⟩
    exact empty (z+y) (by omega) (by rw [seq_at,emit,if_neg off])
  rw [seq_at,emit] at lt
  split at lt
  · next on =>
    have ne : y ≠ i := by rintro rfl;exact no ⟨le_rfl,on⟩
    have := a.size_step (Nat.mod_lt i pos)
    unfold land at lt
    rw [rule_at]
    omega
  · omega

def game (pz : 0 < z) (pw : 0 < w) (e : z+w=p+1) : Nim z w p z where
  val := a.seq
  ban := a.rule
  low := pz
  high := pw
  pos := by omega
  cycle n u := by
    unfold rule
    rw [show n+p+p-z=n+p-z+p by omega,Nat.add_mod_right]
  limits _ _ h := ⟨h.1,by have := h.2.1;omega⟩
  unique := a.seq_inj (by omega)
  legal _ l := a.legal_seq l
  greedy _ l _ lt := a.minimal (by omega) l lt

theorem tight (pz : 0 < z) (pw : 0 < w) (e : z+w=p+1) (ne : S.Nonempty) :
    (a.game pz pw e).exactBand := by
  obtain ⟨d,hd⟩ := ne
  have long := a.long d hd
  obtain ⟨i,li,v,_,_⟩ := a.mark d hd
  have size : 2 ≤ p := by omega
  constructor
  · refine ⟨z+0,?_⟩
    change a.rule (z+0) _
    rw [rule_at,Nat.zero_mod,step]
    omega
  · refine ⟨z+i,?_⟩
    change a.rule (z+i) _
    rw [rule_at,Nat.mod_eq_of_lt li,step]
    omega

end Plan
end
end Mex
