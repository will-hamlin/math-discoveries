import Cycle

/-! An occupied endpoint with too few labels can be enlarged without
allowing a new winning entry. At a loss each endpoint has at least m-d
occupied labels, even when the two ends refer to one room. -/
namespace Rings
open Rooms Classical
noncomputable section
variable {m d : Nat} {same : Prop} {p : Tip m}

def Enough (d : Nat) (p : Tip m) :=
  m ≤ d + number p.1 ∧ m ≤ d + number p.2

theorem almost (i : Fin m) : number (fun j => j ≠ i) + 1 = m := by
  have e : (fun j => j ≠ i ∨ j=i) = (fun _ => True) := by funext j; simp [Classical.or_iff_not_imp_left]
  have h := insert_count (p := fun j => j ≠ i) (j := i) (by simp)
  rwa [e,all_count,eq_comm] at h

theorem bound_one (h : EndLoss 1 same p) : Enough 1 p := by
  have v := eligible_valid h.1.1
  have ne := (one v).mp h.1.1
  have ex : ∃ i, ¬p.1 i ∧ ¬p.2 i := by
    apply Classical.byContradiction
    intro hn
    apply ne
    intro i
    exact Classical.byContradiction fun hg => hn ⟨i,(not_or.mp hg)⟩
  obtain ⟨i,u,w⟩ := ex
  let a := fun j => j ≠ i
  have l : Le p (a,a) := by
    constructor
    · exact fun j hj e => u (e ▸ hj)
    · exact fun j hj e => w (e ▸ hj)
  have valid : Valid (a,a) := by
    have nz : a ≠ empty := fun e => v.1 (below_empty (e ▸ l.1))
    exact ⟨nz,nz⟩
  have el : eligible 1 (a,a) := (one valid).mpr fun c => (c i).elim (· rfl) (· rfl)
  have e := h.2 (a,a) ⟨el,fun _ => rfl⟩ l
  rw [e]
  have t : number a + 1 = m := almost i
  change m ≤ 1+number a ∧ m ≤ 1+number a
  omega

theorem one_more {a : Labels m} (h : number a < m) :
    ∃ b, Below a b ∧ number b = number a+1 := by
  obtain ⟨b,u,_,e⟩ := sandwich (below_all a) (k := number a+1)
    (by omega) (by rw [show number (allSeats : Labels m) = m from all_count]; omega)
  exact ⟨b,u,e⟩

theorem blocked {a b c : Labels m} (x : a = b ∨ d+number b < m)
    (l : m ≤ d+number c) (t : Below c b) : Below c a := by
  rcases x with rfl|h
  · exact t
  · have := number_mono t
    omega

theorem raise_safe {q : Tip m} (h : eligible (d+2) p) (l : Le p q)
    (x : p.1=q.1 ∨ (d+1)+number q.1<m)
    (y : p.2=q.2 ∨ (d+1)+number q.2<m)
    (u : ∀ r : Tip m, layer (d+1) r → Enough (d+1) r)
    (v : ∀ r : Tip m, layer d r → Enough d r) : eligible (d+2) q := by
  have t := eligible_valid h
  have tq : Valid q := by
    constructor
    · intro e
      exact t.1 (below_empty (e ▸ l.1))
    · intro e
      exact t.2 (below_empty (e ▸ l.2))
  have g := (two_or_more t).mp h
  apply (two_or_more tq).mpr
  constructor
  · rintro ⟨r,w,c⟩
    apply g.1
    refine ⟨r,w,?_⟩
    rcases c with ⟨f,k⟩|⟨f,k⟩
    · exact Or.inl ⟨blocked x (u _ w).1 f,under_trans l.2 k⟩
    · exact Or.inr ⟨under_trans l.1 f,blocked y (u _ w).2 k⟩
  · rintro ⟨r,w,f,k⟩
    have hx := (v r w).1
    have hy := (v r w).2
    exact g.2 ⟨r,w,blocked x (by omega) f,blocked y (by omega) k⟩

theorem bound (hm : 0 < m) (h : EndLoss d same p) : Enough d p := by
  induction d using Nat.strongRecOn generalizing same p with
  | ind d ih =>
    cases d with
    | zero =>
      rw [(empty_gap hm same p).mp h]
      simp [Enough,filled]
      exact Nat.le_of_eq all_count.symm
    | succ d =>
      cases d with
      | zero => exact bound_one h
      | succ d =>
        have earlier (i : Nat) (hi : i<d+2) (r : Tip m) (g : layer i r) : Enough i r :=
          ih i hi ((separate (same := False) id hm i _).mpr g)
        have safe {q : Tip m} (l : Le p q)
            (x : p.1=q.1 ∨ (d+1)+number q.1<m)
            (y : p.2=q.2 ∨ (d+1)+number q.2<m) (eq : same → q.1=q.2) : p=q :=
          h.2 q ⟨raise_safe h.1.1 l x y (earlier _ (by omega)) (earlier _ (by omega)),eq⟩ l
        have left : m ≤ d+2+number p.1 := by
          apply Nat.le_of_not_gt
          intro hx
          obtain ⟨b,l,t⟩ := one_more (a := p.1) (by omega)
          have e : p.1 = b := by
            by_cases g : same
            · have eq := h.1.2 g
              exact congrArg Prod.fst (safe (q := (b,b)) ⟨l,by rw [←eq]; exact l⟩
                (Or.inr (by simp; omega)) (Or.inr (by simp; omega)) (fun _ => rfl))
            · exact congrArg Prod.fst (safe (q := (b,p.2)) ⟨l,below_refl _⟩
                (Or.inr (by simp; omega)) (Or.inl rfl) (fun a => (g a).elim))
          rw [e] at t
          omega
        refine ⟨left,?_⟩
        by_cases g : same
        · rw [←h.1.2 g]; exact left
        apply Nat.le_of_not_gt
        intro hx
        obtain ⟨b,l,t⟩ := one_more (a := p.2) (by omega)
        have e : p.2 = b := congrArg Prod.snd (safe (q := (p.1,b))
          ⟨below_refl _,l⟩ (Or.inl rfl) (Or.inr (by simp; omega)) (fun a => (g a).elim))
        rw [e] at t
        omega

theorem capacity {n : Nat} (h : First (ring n) m) : m ≤ n := by
  obtain ⟨v,i,g⟩ := h
  have := v.isLt
  have := i.isLt
  have z := (bound (by omega : 0<m) ((opening v i).mp g)).1
  change m ≤ n-1 + number (fun j => j=i) at z
  rw [singleton_count] at z
  omega

end
end Rings
