import SmallForms

/-! Encode an ordered forest with s nodes by 2s+1 bits. The code can be read from the left. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

def trace : Form → List Bool
  | .nil => [false]
  | .branch a b => true :: (trace a ++ trace b)

theorem trace_length (u : Form) : (trace u).length=2*u.count+1 := by
  induction u <;> simp_all [trace,Form.count] <;> omega

theorem trace_left (v w : Form) (a b : List Bool) (h : trace v ++ a=trace w ++ b) :
    v=w ∧ a=b := by
  induction v generalizing w a b with
  | nil => cases w <;> simp_all [trace]
  | branch x y u l =>
    cases w with
    | nil => simp [trace] at h
    | branch r s =>
      simp only [trace,List.cons_append,List.cons.injEq,List.append_assoc] at h
      obtain ⟨rfl,t⟩ := u r _ _ h.2
      obtain ⟨rfl,t'⟩ := l s _ _ t
      exact ⟨rfl,t'⟩

def bits : List Bool → Nat
  | [] => 0
  | h::t => (if h then 1 else 0)+2*bits t

theorem below (a : List Bool) : bits a<2^a.length := by
  induction a with
  | nil => simp [bits]
  | cons x a ih =>
    rw [bits,List.length_cons,Nat.pow_succ]; split <;> omega

theorem bits_same {a b : List Bool} (h : a.length=b.length) (e : bits a=bits b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons] at h
      simp only [bits] at e
      have t : x=y := by cases x <;> cases y <;> simp at e ⊢ <;> omega
      subst y; rw [ih (b:=b) (by omega) (by omega)]

def padded (n : Nat) (x : Form) := trace x ++ List.replicate (2*n-(trace x).length) false
theorem fixed (n : Nat) (x : Form) (h : x.count<n) : (padded n x).length=2*n := by
  simp [padded,trace_length]; omega

theorem many_shapes {xs : List Form} {n : Nat} (a : xs.Nodup)
    (l : ∀ x, x ∈ xs → x.count<n) : xs.length≤4^n := by
  let f := fun x => bits (padded n x)
  have t : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply a.imp_of_mem
    intro x y u v e s
    have eq := bits_same ((fixed n x (l x u)).trans (fixed n y (l y v)).symm) s
    exact e (trace_left x y _ _ eq).1
  have h := t.length_le_of_subset (l₂:=List.range (4^n)) (by
    intro z e
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp e
    apply List.mem_range.mpr
    have u := below (padded n x)
    rw [fixed n x (l x w),Nat.pow_mul] at u
    exact u)
  rwa [List.length_map,List.length_range] at h

end
end StoneValues.Linear.Wood
