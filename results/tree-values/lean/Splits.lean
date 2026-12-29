import Std

/-! All ways to split a list into two complementary sublists. -/
namespace StoneValues.Six

def splits : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::xs =>
    (splits xs).map (fun p => (x::p.1,p.2)) ++ (splits xs).map (fun p => (p.1,x::p.2))

variable {xs r d : List Nat}

theorem apart (nd : xs.Nodup) (h : (r,d) ∈ splits xs) :
    r.Sublist xs ∧ d.Sublist xs ∧ (∀ x, x∈xs ↔ x∈r ∨ x∈d) ∧
    ∀ x, x∈r → x∉d := by
  induction xs generalizing r d with
  | nil =>
    simp [splits] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons a xs ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [splits,List.mem_append] at h
    rcases h with l|l
    · obtain ⟨⟨p,q⟩,m,e⟩ := List.mem_map.mp l
      cases e
      obtain ⟨u,v,b,c⟩ := ih ok m
      refine ⟨u.cons_cons _,v.cons _,?_,?_⟩
      · intro x; simp [b,or_assoc]
      · intro x t
        rcases List.mem_cons.mp t with rfl|j
        · exact fun h => no (v.subset h)
        · exact c x j
    · obtain ⟨⟨p,q⟩,m,e⟩ := List.mem_map.mp l
      cases e
      obtain ⟨u,v,b,c⟩ := ih ok m
      refine ⟨u.cons _,v.cons_cons _,?_,?_⟩
      · intro x; simp [b,or_left_comm]
      · intro x t f
        rcases List.mem_cons.mp f with rfl|j
        · exact no (u.subset t)
        · exact c x t j

theorem assign (xs : List Nat) (p : Nat → Prop) :
    ∃ r d, (r,d) ∈ splits xs ∧ (∀ x, x∈r ↔ x∈xs ∧ ¬p x) ∧
      ∀ x, x∈d ↔ x∈xs ∧ p x := by
  classical
  induction xs with
  | nil => exact ⟨[],[],by simp [splits]⟩
  | cons a xs ih =>
    obtain ⟨r,d,h,b,c⟩ := ih
    by_cases t : p a
    · refine ⟨r,a::d,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(r,d),h,rfl⟩)),?_,?_⟩
      · intro x; by_cases e : x=a <;> simp [b,e,t]
      · intro x; by_cases e : x=a <;> simp [c,e,t]
    · refine ⟨a::r,d,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(r,d),h,rfl⟩)),?_,?_⟩
      · intro x; by_cases e : x=a <;> simp [b,e,t]
      · intro x; by_cases e : x=a <;> simp [c,e,t]

theorem subset (u : r.Sublist xs) : ∃ d, (r,d) ∈ splits xs := by
  induction u with
  | slnil => exact ⟨[],by simp [splits]⟩
  | cons x _ ih =>
    obtain ⟨d,t⟩ := ih
    exact ⟨x::d,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,t,rfl⟩))⟩
  | cons_cons x _ ih =>
    obtain ⟨d,t⟩ := ih
    exact ⟨d,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,t,rfl⟩))⟩

def six := [1,2,3,4,5,6]
def legal (f t : Nat) (d : List Nat) := t < if d=[] then f else f+1

theorem legal_iff {f t : Nat} : legal f t d ↔ t≤f ∧ (t<f ∨ d≠[]) := by
  unfold legal
  by_cases e : d=[]
  · simp [e]; omega
  · simp [e]; omega

end StoneValues.Six
