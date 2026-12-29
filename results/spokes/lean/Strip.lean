import Spending

/-! At pile size s we need only remember which values from s-D through
s+H-1 have appeared at smaller sizes, for each of the k+1 positions. -/
namespace Spokes

def seen (g : Values) (i s z : Nat) := ∃ t, t<s ∧ g i t=z

def Uniform (g : Values) (k D H : Nat) : Prop :=
  ∀ i, i≤k → ∀ s, s≤g i s+D ∧ g i s≤s+H

def Same (g : Values) (k D s p : Nat) : Prop :=
  ∀ i, i≤k → ∀ z, s≤z+D → (seen g i s z ↔ seen g i (s+p) (z+p))

variable {g : Values} {R : Rules} {i s p k z D H : Nat}

theorem seen_lt (h : Uniform g k D H) (hi : i≤k) (e : seen g i s z) : z<s+H := by
  obtain ⟨t,l,rfl⟩ := e
  have := (h i hi t).2
  omega

theorem same_somewhere (h : Uniform g k D H) :
    ∃ s p, D≤s ∧ 0<p ∧ s+p≤D+2^((k+1)*(D+H)) ∧ Same g k D s p := by
  obtain ⟨a,b,l,u,eq⟩ := repeat_box (fun x j r => seen g j (D+x) (x+r)) (k+1) (D+H)
  refine ⟨D+a,b-a,by omega,by omega,by omega,?_⟩
  intro i hi z hz
  by_cases bound : z<D+a+H
  · have f := eq i (by omega) (z-a) (by omega)
    rw [show a+(z-a)=z by omega] at f
    rwa [show D+a+(b-a)=D+b by omega,show z+(b-a)=b+(z-a) by omega]
  · constructor
    · intro e
      have := seen_lt h hi e
      omega
    · intro e
      have := seen_lt h hi e
      omega

theorem match_reach (hs : Same g k D s p) (hi : i≤k)
    (prior : ∀ j, j<i → g j (s+p)=g j s+p) (hz : s≤z+D) :
    reach R g i s z ↔ reach R g i (s+p) (z+p) := by
  constructor
  · rintro (e|⟨j,t,l,a,w,e⟩)
    · exact .inl ((hs i hi z hz).mp e)
    · rcases w with rfl|⟨b,u⟩
      · exact .inr ⟨j,_,l,a,.inl rfl,by rw [prior j l,e]⟩
      · obtain ⟨r,v,f⟩ := (hs j (by omega) z hz).mp ⟨t,u,e⟩
        exact .inr ⟨j,r,l,a,.inr ⟨b,v⟩,f⟩
  · rintro (e|⟨j,t,l,a,w,e⟩)
    · exact .inl ((hs i hi z hz).mpr e)
    · rcases w with rfl|⟨b,u⟩
      · have m := prior j l
        exact .inr ⟨j,_,l,a,.inl rfl,by omega⟩
      · obtain ⟨r,v,f⟩ := (hs j (by omega) z hz).mpr ⟨t,u,e⟩
        exact .inr ⟨j,r,l,a,.inr ⟨b,v⟩,f⟩

theorem now (h : Good R g k) (range : Uniform g k D H) (hs : Same g k D s p)
    (start : D≤s) (hi : i≤k) : g i (s+p)=g i s+p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have prior : ∀ j, j<i → g j (s+p)=g j s+p := fun j l => ih j l (by omega)
    have a := (range i hi s).1
    have b := (range i hi (s+p)).1
    by_cases u : g i s+p < g i (s+p)
    · have left := (match_reach hs hi prior (R:=R) (z:=g i s) (by omega)).mpr
      exact False.elim ((h i hi s).1 (left ((h i hi (s+p)).2 _ u)))
    by_cases v : g i (s+p) < g i s+p
    · have right := (match_reach hs hi prior (R:=R) (z:=g i (s+p)-p) (by omega)).mp
      have r := right ((h i hi s).2 _ (by omega))
      rw [show g i (s+p)-p+p=g i (s+p) by omega] at r
      exact False.elim ((h i hi (s+p)).1 r)
    omega

theorem seen_succ : seen g i (s+1) z ↔ seen g i s z ∨ g i s=z := by
  constructor
  · rintro ⟨t,a,b⟩
    by_cases e : t=s
    · exact .inr (by rwa [←e])
    · exact .inl ⟨t,by omega,b⟩
  · rintro (⟨t,a,b⟩|e)
    · exact ⟨t,by omega,b⟩
    exact ⟨s,by omega,e⟩

theorem step (h : Good R g k) (range : Uniform g k D H) (hs : Same g k D s p) (start : D≤s) :
    Same g k D (s+1) p := by
  intro i hi z hz
  rw [show s+1+p=s+p+1 by omega,seen_succ,seen_succ,hs i hi z (by omega),now h range hs start hi]
  simp only [Nat.add_right_cancel_iff]

theorem lift (h : Good R g k) (range : Uniform g k D H) (hs : Same g k D s p) (start : D≤s) :
    ∀ t, s≤t → ∀ j, j≤k → g j (t+p)=g j t+p := by
  intro t l j hj
  have keep (u : Nat) : Same g k D (s+u) p := by
    induction u with
    | zero => exact hs
    | succ u ih => exact step (s:=s+u) h range ih (by omega)
  have e := keep (t-s)
  rw [show s+(t-s)=t by omega] at e
  exact now h range e (by omega) hj

theorem with_bounds (h : Good R g k) (range : Uniform g k D H) :
    ∃ s p, 0<p ∧ s+p≤D+2^((k+1)*(D+H)) ∧
      ∀ t, s≤t → ∀ j, j≤k → g j (t+p)=g j t+p := by
  obtain ⟨s,p,l,u,b,e⟩ := same_somewhere range
  exact ⟨s,p,u,b,lift h range e l⟩

theorem additive (h : Good R g k) :
    ∃ s p, 0<p ∧ s+p≤k+2^((k+1)*(2*k)) ∧
      ∀ t, s≤t → ∀ j, j≤k → g j (t+p)=g j t+p := by
  have range : Uniform g k k k := by
    intro i hi t
    have := upper h hi t
    have := lower h hi t
    omega
  rw [show 2*k=k+k by omega]
  exact with_bounds h range

end Spokes
