import Pairs

/-! The update on adjacent antichains can be undone. Restrict to the
induced order on pairs not ruled out by the middle layer. The new layer
records the maximal elements outside the upset of the old layer. -/
namespace Rings
open Rooms
open Classical
noncomputable section

variable {m : Nat}

/-- A point in the induced order is above the previous layer precisely
when it is below no member of the next layer. -/
theorem recover_up {s : Frame m} (p : Tip m) (h : Open s.2 p) :
    (∃ q, s.1 q ∧ Le q p) ↔ ¬∃ q, (step s).2 q ∧ Le p q := by
  constructor
  · rintro ⟨q,hq,l⟩ ⟨r,hr,k⟩
    exact hr.1.2 ⟨q,hq,l.trans k⟩
  · intro hn
    apply Classical.byContradiction
    intro hp
    exact hn (above (F := Free s) ⟨h,hp⟩)

def Omitted (u : Frame m) (p : Tip m) :=
  Open u.1 p ∧ ¬∃ q, u.2 q ∧ Le p q

def previous (u : Frame m) : Frame m :=
  (fun p => Omitted u p ∧ ∀ q, Omitted u q → Le q p → q = p, u.1)

theorem recover {s : Frame m} (h : Coherent s) : previous (step s) = s := by
  refine Prod.ext ?_ rfl
  funext p
  apply propext
  have inc {x : Tip m} (hx : s.1 x) : Omitted (step s) x :=
    ⟨h.2.2.1 _ hx,(recover_up _ (h.2.2.1 _ hx)).mp ⟨x,hx,Le.refl _⟩⟩
  constructor
  · rintro ⟨hx,minimal⟩
    obtain ⟨q,hq,l⟩ := (recover_up p hx.1).mpr hx.2
    exact (minimal q (inc hq) l) ▸ hq
  · intro hp
    refine ⟨inc hp,?_⟩
    rintro q ⟨hq,nq⟩ l
    obtain ⟨r,hr,k⟩ := (recover_up (s := s) q hq).mpr nq
    have e : r = p := (h.1 _ hr).2 _ hp (k.trans l)
    rw [e] at k
    exact l.antisymm k

theorem step_unique {s t : Frame m} (a : Coherent s) (b : Coherent t)
    (h : step s = step t) : s = t := by
  rw [← recover a, h, recover b]

/-- A list covering all functions into Prop on a finite domain. -/
private def subsets {α : Type} : List α → List (α → Prop)
  | [] => [fun _ => False]
  | x::xs => (subsets xs) ++ (subsets xs).map fun p y => p y ∨ y = x

private theorem restrictions {α : Type} (xs : List α) (p : α → Prop) :
    (fun a => a ∈ xs ∧ p a) ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    rw [subsets, List.mem_append]
    by_cases h : p x
    · right
      apply List.mem_map.mpr
      refine ⟨_,ih,?_⟩
      funext y
      apply propext
      simp only [List.mem_cons]
      grind
    · left
      have e : (fun a => a ∈ x::xs ∧ p a) = (fun a => a ∈ xs ∧ p a) := by
        funext y
        apply propext
        simp only [List.mem_cons]
        grind
      rw [e]
      exact ih

private theorem powers {α : Type} (xs : List α) (u : ∀ x, x ∈ xs) (p : α → Prop) :
    p ∈ subsets xs := by
  have e : (fun a => a ∈ xs ∧ p a) = p := by funext a; simp [u]
  exact e ▸ restrictions xs p

private def pairs {α : Type} (xs : List α) : List (α × α) :=
  xs.flatMap fun x => xs.map fun y => (x,y)

private theorem both {α : Type} (xs : List α) (u : ∀ x, x ∈ xs) (p : α × α) :
    p ∈ pairs xs := by
  exact List.mem_flatMap.mpr ⟨p.1,u _, List.mem_map.mpr ⟨p.2,u _,rfl⟩⟩

theorem frames_finite (m : Nat) : ∃ xs : List (Frame m), ∀ s, s ∈ xs := by
  have hs := powers (List.finRange m) List.mem_finRange
  have ht := both _ hs
  have hf := powers _ ht
  exact ⟨_,both _ hf⟩

def run (s : Frame m) : Nat → Frame m
  | 0 => s
  | k+1 => step (run s k)

theorem run_ok {s : Frame m} (h : Coherent s) (i : Nat) : Coherent (run s i) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact step_ok ih

theorem repeats {s : Frame m} (h : Coherent s) :
    ∃ k, 0 < k ∧ ∀ i, run s (k+i) = run s i := by
  have cancel {i j : Nat} (lt : i < j) (e : run s i = run s j) :
      ∃ k, 0 < k ∧ run s k = s := by
    induction i generalizing j with
    | zero => exact ⟨j,lt,e.symm⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact ih (by omega : i < j) (step_unique (run_ok h i) (run_ok h j) e)
  have hit : ∃ k, 0 < k ∧ run s k = s := by
    apply Classical.byContradiction
    intro hn
    have inj : ∀ {i j}, run s i = run s j → i = j := by
      intro i j e
      have a : ¬i < j := fun lt => hn (cancel lt e)
      have b : ¬j < i := fun lt => hn (cancel lt e.symm)
      omega
    obtain ⟨xs,hxs⟩ := frames_finite m
    have nd : ((List.range (xs.length+1)).map (run s)).Nodup :=
      (List.nodup_range (n := xs.length+1)).map (run s)
      (fun _ _ hn he => hn (inj he))
    have bound := nd.length_le_of_subset (show (List.range (xs.length+1)).map (run s) ⊆ xs
      from fun {_} _ => hxs _)
    simp at bound
    omega
  obtain ⟨k,hk,e⟩ := hit
  refine ⟨k,hk,?_⟩
  intro i
  induction i with
  | zero => exact e
  | succ i ih => rw [← Nat.add_assoc,run,run,ih]

end
end Rings
