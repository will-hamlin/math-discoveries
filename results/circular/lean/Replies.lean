import Second

/-! From width 25, every winning reply either takes a single
horizontal neighbor or takes every available neighbor. -/
open Chain
namespace Circular

def oneSide (x a b c : Nat) : Prop :=
  a = x ∧ ((b = x ∧ c = 0) ∨ (b = 0 ∧ c = x))

def everySide (x a b c : Nat) : Prop :=
  a = x ||| near graph x ∧ b=x ∧ c=x

def response (n r a b c : Nat) : Prop :=
  (n%3 = (if r=1 then 0 else 2) ∧ oneSide (2^r) a b c) ∨
  (n%3 = (if r=1 then 1 else 0) ∧ everySide (2^r) a b c)

instance (n r a b c : Nat) : Decidable (response n r a b c) := by
  unfold response oneSide everySide
  infer_instance

set_option maxHeartbeats 0 in
theorem two_columns : ∀ (a b : Fin 8),
    drift (Cylinder.go (Cylinder.go 0 a.val) b.val) (25+3) =
    drift (Cylinder.go (Cylinder.go 0 a.val) b.val) 25 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem short_check : ∀ (r : Fin 3) (a b c : Fin 8),
    legal (2^r.val) a.val b.val c.val →
      ∀ t : Fin 6, (mark (t.val+22) a.val b.val c.val = true ↔
        response (t.val+22+3) r.val a.val b.val c.val) := by
  decide +kernel

theorem repeats_reply {r t a b c : Nat} (hr : r < 3) (ht : 22 ≤ t)
    (h : legal (2^r) a b c) : mark t a b c = true ↔ response (t+3) r a b c := by
  have ⟨ha,_,_,hb,_,hc,_⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hl : t < 28
    · have g := short_check ⟨r,hr⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ h ⟨t-22,by omega⟩
      simpa only [Nat.sub_add_cancel ht] using g
    obtain ⟨u,rfl⟩ : ∃ u, t = u+3 := ⟨t-3,by omega⟩
    have e : mark (u+3) a b c = mark u a b c := by
      unfold mark
      rw [drift_three (two_columns ⟨a,ha⟩ ⟨b,hb⟩) u (by omega)]
    rw [e]
    refine Iff.trans (ih u (by omega) (by omega)) ?_
    simp only [response,show (u+3+3)%3=(u+3)%3 by omega]

theorem winning_reply (k : Kernel (Cylinder.yes 0)) {r t : Nat} (hr : r < 3) (ht : 22 ≤ t)
    (ys : List Nat) :
    (Turn (atCut r (t+2)) ys ∧ Loss ys) ↔
      ∃ a b c, legal (2^r) a b c ∧ response (t+3) r a b c ∧ ys = after t a b c := by
  rw [turns k hr]
  constructor
  · rintro ⟨a,b,c,g,h,e⟩
    exact ⟨a,b,c,g,(repeats_reply hr ht g).mp h,e⟩
  · rintro ⟨a,b,c,g,h,e⟩
    exact ⟨a,b,c,g,(repeats_reply hr ht g).mpr h,e⟩

end Circular
