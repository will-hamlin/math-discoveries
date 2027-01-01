import Forever
import Orders

/-! From an arbitrary finite seed and a periodic list of forbidden deviations
to a bounded stream. No assumption about the order of the seed is needed. -/
namespace Mex

structure Nim (z w p L : ℕ) where
  val : ℕ → ℕ
  ban : ℕ → ℤ → Prop
  low : 0 < z
  high : 0 < w
  pos : 0 < p
  cycle : ∀ n d, ban (n+p) d ↔ ban n d
  limits : ∀ n d, ban n d → -(z:ℤ) < d ∧ d < (w:ℤ)
  unique : Function.Injective val
  legal : ∀ n ≥ L, ¬ ban n ((val n : ℤ)-n)
  greedy : ∀ n ≥ L, ∀ y < val n, (∀ j < n, val j ≠ y) → ban n ((y:ℤ)-n)

namespace Nim
open Finset
open scoped Classical
noncomputable section
variable {z w p L n t y i j B x : ℕ} (a : Nim z w p L)

def fresh (t y : ℕ) := ∀ i < t, a.val i ≠ y

def start := L + (range L).sup a.val + 1 + z

theorem base (b : a.start ≤ t) : L ≤ t ∧ z ≤ t ∧
    ∀ i < L, a.val i+z < t := by
  unfold start at b
  refine ⟨by omega,by omega,?_⟩
  intro i h
  have := le_sup (f := a.val) (mem_range.mpr h)
  omega

theorem before (h : a.fresh t y) (b : y+z < t) : ∀ i, L ≤ i → i < t → a.val i < y := by
  induction t generalizing y with
  | zero => intros;omega
  | succ t ih =>
    intro i l lt
    have v : a.val t < y := by
      rcases lt_trichotomy (a.val t) y with e | e | e
      · exact e
      · exact False.elim (h t (by omega) e)
      · have := (a.limits _ _ (a.greedy t (by omega) y e
          (fun j hj => h j (by omega)))).1
        omega
    by_cases e : i=t
    · exact e.symm ▸ v
    have f : a.fresh t (a.val t) := fun j hj ve => (ne_of_lt hj) (a.unique ve)
    exact lt_trans (ih f (by omega) i l (by omega)) v

theorem fresh_low (b : a.start ≤ t) (h : a.fresh t y) : t ≤ y+z := by
  by_contra l
  have v := a.before h (show y+z < t by omega)
  have c : t-L ≤ y := by
    have e : (Ico L t).image a.val ⊆ range y := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (v _ (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    have := card_le_card e
    rwa [card_image_of_injective _ a.unique,Nat.card_Ico,card_range] at this
  have sub : (range t).image a.val ⊆ range y := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    rw [mem_range]
    rcases lt_or_ge i L with l | l
    · have := le_sup (f := a.val) (mem_range.mpr l)
      unfold start at b
      omega
    exact v _ l (mem_range.mp hi)
  have up := card_le_card sub
  rw [card_image_of_injective _ a.unique,card_range,card_range] at up
  omega

theorem greatest_hole (t : ℕ) :
    ∃ y < t+w, a.fresh t y ∧ ∀ d, y < d → d < t+w → ∃ i < t, a.val i = d := by
  let S := (range (t+w)) \ (range t).image a.val
  have ne : S.Nonempty := by
    have h := a.high
    have l : 0 < S.card := by
      have c := le_card_sdiff ((range t).image a.val) (range (t+w))
      rw [card_range,card_image_of_injective _ a.unique,card_range] at c
      unfold S
      omega
    exact card_pos.mp l
  let y := S.max' ne
  have h : y ∈ S := S.max'_mem ne
  obtain ⟨b,v⟩ := mem_sdiff.mp h
  refine ⟨y,mem_range.mp b,fun i hi e => v (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩),?_⟩
  intro d gt lt
  by_cases yes : d ∈ (range t).image a.val
  · obtain ⟨i,hi,e⟩ := mem_image.mp yes
    exact ⟨i,mem_range.mp hi,e⟩
  have le : d ≤ y := le_max' S d (mem_sdiff.mpr ⟨mem_range.mpr lt,yes⟩)
  omega

theorem history_high (b : a.start ≤ t) (lt : i < t) : a.val i < t+w := by
  obtain ⟨y,cap,fr,full⟩ := a.greatest_hole t
  have lo := a.fresh_low b fr
  have bound : ∀ j < t, y < a.val j → y+1-w ≤ j := by
    intro j l v
    by_cases e : j < L
    · have := (a.base b).2.2 j e
      omega
    have := (a.limits _ _ (a.greedy j (by omega) y v (fun k hk => fr k (by omega)))).2
    omega
  by_contra big
  let T := (Ico (y+1) (t+w))
  have sub : insert (a.val i) T ⊆ (Ico (y+1-w) t).image a.val := by
    intro d hd
    rcases mem_insert.mp hd with e | h
    · subst d
      exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨bound _ lt (by omega),lt⟩,rfl⟩
    obtain ⟨gt,up⟩ := mem_Ico.mp h
    obtain ⟨j,lj,rfl⟩ := full d gt up
    exact mem_image.mpr ⟨j,mem_Ico.mpr ⟨bound _ lj gt,lj⟩,rfl⟩
  have k := (card_le_card sub).trans card_image_le
  have e : a.val i ∉ T := fun h => big (mem_Ico.mp h).2
  rw [card_insert_of_notMem e,Nat.card_Ico] at k
  rw [Nat.card_Ico] at k
  omega

theorem limits_val (b : a.start ≤ t) : t ≤ a.val t+z ∧ a.val t ≤ t+w := by
  have h : a.fresh t (a.val t) := fun i hi e => (ne_of_lt hi) (a.unique e)
  refine ⟨a.fresh_low b h,?_⟩
  by_contra l
  have f : a.fresh t (t+w) := fun i hi => ne_of_lt (a.history_high b hi)
  have := (a.limits _ _ (a.greedy t (a.base b).1 (t+w) (by omega) f)).2
  omega

theorem same_ban (b : n % p = t % p) (d : ℤ) : a.ban n d ↔ a.ban t d := by
  have repeat_ban : ∀ i j, a.ban (i+j*p) d ↔ a.ban i d := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,a.cycle,ih]
  rcases le_total n t with le | le
  · obtain ⟨j,rfl⟩ := shift_by le b
    exact (repeat_ban n j).symm
  obtain ⟨j,rfl⟩ := shift_by le b.symm
  exact repeat_ban t j

end
end Nim
end Mex
