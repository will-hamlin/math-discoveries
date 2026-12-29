import Seed
import TreeGame

/-!
The only vacant rooms are the d successive rooms z 1,...,z d.
Endpoints z 0 and z (d+1) are occupied. These endpoints may coincide.
Other occupied rooms need no particular arrangement. The hypotheses
only constrain edges at vacant rooms.
-/
namespace Rings
open Rooms Classical
noncomputable section

abbrev Route (n : Nat) := Nat → Fin n

variable {n m d : Nat} {E : Graph n} {z : Route n} {s t : State n m}

structure Arc (E : Graph n) (z : Route n) (d : Nat) : Prop where
  once : ∀ i j, 0 < i → i ≤ d → j ≤ d+1 → z i = z j → i = j
  sides : ∀ i, 0 < i → i ≤ d → ∀ w, E (z i) w ↔ w = z (i-1) ∨ w = z (i+1)

def Hole (z : Route n) (d : Nat) (v : Fin n) := ∃ i, 0 < i ∧ i ≤ d ∧ z i = v
def Fits (z : Route n) (d : Nat) (s : State n m) := ∀ v, s v = empty ↔ Hole z d v
def tips (z : Route n) (d : Nat) (s : State n m) : Tip m := (s (z 0),s (z (d+1)))
def Same (z : Route n) (d : Nat) := z 0 = z (d+1)

def Solid (z : Route n) (d : Nat) (s : State n m) :=
  ∀ v, ¬Hole z d v → v ≠ z 0 → v ≠ z (d+1) → s v = allSeats

def Label (z : Route n) (d : Nat) (s : State n m) :=
  Solid z d s ∧ EndLoss d (Same z d) (tips z d s)

theorem Arc.left (a : Arc E z d) : ¬Hole z d (z 0) := by
  rintro ⟨i,h,g,e⟩
  have := a.once i 0 h g (by omega) e
  omega

theorem Arc.right (a : Arc E z d) : ¬Hole z d (z (d+1)) := by
  rintro ⟨i,h,g,e⟩
  have := a.once i (d+1) h g (by omega) e
  omega

theorem Fits.valid (h : Fits z d s) (a : Arc E z d) : Valid (tips z d s) :=
  ⟨fun e => a.left ((h _).mp e), fun e => a.right ((h _).mp e)⟩

theorem Fits.inside (h : Fits z d s) (i : Nat) (hi : 0 < i) (hd : i ≤ d) :
    s (z i) = empty := (h _).mpr ⟨i,hi,hd,rfl⟩

theorem tips_agree (z : Route n) (d : Nat) (s : State n m) (h : Same z d) :
    (tips z d s).1 = (tips z d s).2 := congrArg s h

def Mono (s t : State n m) := ∀ v, Below (s v) (t v)

theorem grows {E : Graph n} (h : Grow E s t) : Mono s t := fun v => (h v).1

theorem Mono.active {v : Fin n} (h : Mono s t) (hv : s v ≠ empty) : t v ≠ empty := by
  intro he
  exact hv (below_empty (he ▸ h v))

theorem Mono.tips_le (h : Mono s t) (z : Route n) (d : Nat) :
    Le (tips z d s) (tips z d t) := ⟨h _,h _⟩

/-- New colors in an empty room can only come from an old endpoint. -/
theorem grow_gap (a : Arc E z d) (h : Fits z d s) :
    Grow E s t ↔ Mono s t ∧ ∀ i, 0 < i → i ≤ d → ∀ j, t (z i) j →
      (i=1 ∧ s (z 0) j) ∨ (i=d ∧ s (z (d+1)) j) := by
  constructor
  · intro g
    refine ⟨grows g,?_⟩
    intro i hi hd j hj
    have hn : ¬s (z i) j := by rw [h.inside i hi hd]; exact id
    obtain ⟨w,k,hk,r⟩ := (g (z i)).2 j hj hn
    rcases r with ⟨eq,_⟩ | ⟨hw,rfl⟩
    · rw [← eq,h.inside i hi hd] at hk
      exact False.elim hk
    rcases (a.sides i hi hd w).mp hw with rfl | rfl
    · by_cases he : i = 1
      · left; subst i; exact ⟨rfl,hk⟩
      rw [h.inside (i-1) (by omega) (by omega)] at hk
      exact False.elim hk
    · by_cases he : i = d
      · right; subst i; exact ⟨rfl,hk⟩
      rw [h.inside (i+1) (by omega) (by omega)] at hk
      exact False.elim hk
  · rintro ⟨u,limit⟩ v
    refine ⟨u v,?_⟩
    intro j hj hn
    by_cases old : s v = empty
    · obtain ⟨i,hi,hd,rfl⟩ := (h v).mp old
      rcases limit i hi hd j hj with ⟨e,hh⟩ | ⟨e,hh⟩
      · exact ⟨z 0,j,hh,Or.inr ⟨(a.sides i hi hd _).mpr (Or.inl (by rw [e])),rfl⟩⟩
      · exact ⟨z (d+1),j,hh,Or.inr ⟨(a.sides i hi hd _).mpr (Or.inr (by rw [e])),rfl⟩⟩
    · obtain ⟨k,hk⟩ := present.mp old
      exact ⟨v,k,hk,Or.inl ⟨rfl,fun he => hn (he.symm ▸ hk)⟩⟩

theorem same_gap (a : Arc E z d) (h : Fits z d s) (k : Fits z d t) :
    Grow E s t ↔ Mono s t := by
  rw [grow_gap a h]
  refine ⟨And.left, fun u => ⟨u,?_⟩⟩
  intro i hi hd j hj
  rw [k.inside i hi hd] at hj
  exact False.elim hj

theorem Solid.fixed (u : Solid z d s) (h : Fits z d s) (k : Fits z d t)
    (g : Mono s t) (e : tips z d s = tips z d t) : s = t := by
  funext v
  by_cases hv : Hole z d v
  · rw [(h _).mpr hv,(k _).mpr hv]
  by_cases hl : v = z 0
  · subst v; exact congrArg Prod.fst e
  by_cases hr : v = z (d+1)
  · subst v; exact congrArg Prod.snd e
  exact under_eq (g v) (by rw [u v hv hl hr]; exact below_all _)

def pack (z : Route n) (d : Nat) (p : Tip m) : State n m :=
  fun v => if Hole z d v then empty else
    if v = z 0 then p.1 else if v = z (d+1) then p.2 else allSeats

theorem pack_solid (z : Route n) (d : Nat) (p : Tip m) : Solid z d (pack z d p) := by
  intro v hv hl hr
  simp [pack,hv,hl,hr]

theorem pack_fits (hm : 0 < m) {p : Tip m} (v : Valid p) (z : Route n) (d : Nat) :
    Fits z d (pack z d p) := by
  intro w
  have ha : (allSeats : Labels m) ≠ empty := (full_valid hm).1
  simp only [pack]
  split
  · simp_all
  split
  · simp_all [Valid]
  split <;> simp_all [Valid]

theorem pack_tips (a : Arc E z d) {p : Tip m} (agree : Same z d → p.1 = p.2) :
    tips z d (pack z d p) = p := by
  have eq : z (d+1) = z 0 → p.1 = p.2 := fun h => agree h.symm
  apply Prod.ext
  · simp [tips,pack,a.left]
  · simpa [tips,pack,a.right] using eq

theorem pack_mono (h : Fits z d s) {p : Tip m} (l : Le (tips z d s) p) :
    Mono s (pack z d p) := by
  intro v
  unfold pack
  split
  next hv => rw [(h v).mpr hv]; exact below_refl _
  split
  next hv => subst v; exact l.1
  split
  next hv => subst v; exact l.2
  exact below_all _

end
end Rings
