import Separation

/-! Orient every finite simple graph passing the usual leaf test, without assuming a connected root. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} {G : Graph V} {S : SetOf V} {x : V}

def LeafTest (G : Graph V) := ∀ S : SetOf V, (∃ v, S v) →
  ∃ v, S v ∧ ∀ x y, S x → S y → G v x → G v y → x=y

def addOne (F : Roots V) (x : V) (p : Option V) (e : p≠some x)
    (free : ∀ y, F.parent y≠some x) : Roots V where
  parent v := if v=x then p else F.parent v
  depth v := if v=x then (p.map (fun i => F.depth i+1)).getD 0 else F.depth v
  bound := F.bound+1
  level v := by
    split
    · cases p with
      | none => simp
      | some y => simpa using F.level y
    · have := F.level v; omega
  rises i j h := by
    by_cases a : i=x
    · subst i
      simp only [ite_true] at h ⊢
      have b : j≠x := fun u => e (h.trans (congrArg _ u))
      rw [if_neg b,h]; rfl
    · rw [if_neg a] at h ⊢
      have b : j≠x := by
        intro v; subst j
        exact free i h
      rw [if_neg b]; exact F.rises _ _ h

def cropped (G : Graph V) (S : SetOf V) (x y : V) := S x ∧ S y ∧ G x y

theorem choose_parent (s : Simple G) (_a : S x)
    (one : ∀ i j, S i → S j → G x i → G x j → i=j) :
    ∃ p : Option V, p≠some x ∧ ∀ y, p=some y ↔ S y ∧ G x y := by
  by_cases h : ∃ y, S y ∧ G x y
  · obtain ⟨y,b,c⟩ := h
    refine ⟨some y,fun e => s.1 x (Option.some.inj e ▸ c),?_⟩
    intro z
    constructor
    · intro d; obtain rfl := Option.some.inj d; exact ⟨b,c⟩
    · exact fun u => congrArg some (one y z b u.1 c u.2)
  · exact ⟨none,by simp,fun y => ⟨by simp,fun v => (h ⟨y,v⟩).elim⟩⟩

theorem oriented [Covered V] (s : Simple G) (a : LeafTest G) (S : SetOf V) :
    ∃ F : Roots V, ∀ i j, F.edges i j ↔ cropped G S i j := by
  induction eq : size S using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases l : ∃ v, S v
    · obtain ⟨x,b,c⟩ := a S l
      let T := fun y => S y ∧ y≠x
      have lt : size T<size S := strict (fun y r => r.1) (x:=x) (fun h => h.2 rfl) b
      obtain ⟨F,g⟩ := ih (size T) (by omega) T rfl
      obtain ⟨p,e,f⟩ := choose_parent s b c
      have none (y) : F.parent y≠some x := fun t => ((g y x).mp (.inl t)).2.1.2 rfl
      refine ⟨addOne F x p e none,?_⟩
      intro i j
      by_cases d : i=x
      · subst i
        by_cases v : j=x
        · subst j; simp [Roots.edges,addOne,e,cropped,s.1]
        · simp only [Roots.edges,addOne,ite_true,if_neg v,cropped]
          rw [f]
          simp [b,none j]
      by_cases v : j=x
      · subst j
        simp only [Roots.edges,addOne,ite_true,if_neg d,cropped]
        rw [f]
        simp [b,none i,s.2 x i]
      · simp only [Roots.edges,addOne,if_neg d,if_neg v]
        simpa [Roots.edges,cropped,T,d,v] using g i j
    · let F : Roots V := ⟨fun _ => none,fun _ => 0,0,fun _ => Nat.le_refl _,by simp⟩
      exact ⟨F,fun i j => by have d : ¬S i := fun t => l ⟨i,t⟩; simp [F,Roots.edges,cropped,d]⟩

theorem to_forest [Covered V] (s : Simple G) (a : LeafTest G) : Forest G := by
  obtain ⟨F,t⟩ := oriented s a (all V)
  exact ⟨F,by funext x y; exact propext (by simpa [cropped,all] using (t x y).symm)⟩

theorem ordinary {k : Nat} (h : 2^64≤k) :
    ∃ (W : Type) (_ : Covered W) (H : Graph W) (o : W),
      Simple H ∧ Universal H o ∧ WithinTwo H ∧ H.value=k ∧
      order W≤310*k ∧ ¬LeafTest H ∧
      ∀ (V : Type) (_ : Covered V) (T : Graph V), Simple T → LeafTest T → T.value=k →
        order W+k+12≤order V := by
  obtain ⟨W,c,H,o,s,u,v,z,t,p,y⟩ := separation h
  exact ⟨W,c,H,o,s,u,v,z,t,fun e => p (to_forest s e),
    fun V _ T i j => y V _ T (to_forest i j)⟩

end
end StoneValues.Linear.Wood
