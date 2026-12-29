import Exposure

/-! Realize all low-count transitions by choosing the specified
number of branch heads and any required old free sites. -/
namespace StoneValues.Trees
open Classical Node Graph Small
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p : SetOf (Node l w)}

def extend (p : SetOf (Node l w)) (keep : SetOf (Node l w))
    (B : SetOf (Fin n)) (v : Node l w) :=
  p v ∨ (loose p v ∧ ¬keep v) ∨ ∃ i, B i ∧ v=branch i

theorem select (c : closed p) {r a b : Nat}
    (h : possible (size (loose p)) (countAt p 1) (countAt p 2) r a b) :
    ∃ q, (link l w).Move p q ∧ countAt q 1=a ∧ countAt q 2=b ∧
      size (loose q)=now (countAt p 1) (countAt p 2) r a b := by
  obtain ⟨u,x,y,less⟩ := h
  obtain ⟨K,hk,len⟩ := pick u
  obtain ⟨B,s,z,t1,t2⟩ := choose_groups w (waiting p)
    (a:=countAt p 1-a) (b:=countAt p 2-b) (Nat.sub_le _ _) (Nat.sub_le _ _)
  let q := extend p K B
  have change : changedAt p q=B := by
    funext i
    apply propext
    constructor
    · rintro ⟨d,h⟩
      rcases h with m|⟨m,_⟩|⟨j,t,e⟩
      · exact (d m).elim
      · contradiction
      · cases e; exact t
    · exact fun h => ⟨s _ h,.inr (.inr ⟨i,h,rfl⟩)⟩
  have rem : kept p q=K := by
    funext v
    apply propext
    constructor
    · rintro ⟨d,m⟩
      exact byContradiction (fun h => m (.inr (.inl ⟨d,h⟩)))
    · intro h
      have d := hk _ h
      refine ⟨d,?_⟩
      rintro (m|⟨_,m⟩|⟨i,_,rfl⟩)
      · exact (loose_free c _ d).1.1 m
      · exact m h
      · contradiction
  have m : (link l w).Move p q := by
    refine ⟨fun _ t => .inl t,?_,?_⟩
    · intro eq
      have o : size (group w B 1)=0 ∧ size (group w B 2)=0 := by
        have no (j : Nat) : size (group w B j)=0 := by
          rw [zero,←change,←eq]
          exact fun i v => v.1.1 v.1.2
        exact ⟨no 1,no 2⟩
      have g : kept p q=loose p := by
        rw [←eq]
        funext v
        exact propext ⟨And.left,fun d => ⟨d,(loose_free c _ d).1.1⟩⟩
      rw [←rem,g] at len
      omega
    · intro v t new
      rcases t with e|⟨f,_⟩|⟨i,u,rfl⟩
      · exact (new e).elim
      · exact (loose_free c _ f).1
      · exact ⟨new,hub,c.1,.inl rfl⟩
  have e1 := counts m 1
  have e2 := counts m 2
  rw [change,t1] at e1
  rw [change,t2] at e2
  refine ⟨q,m,by omega,by omega,?_⟩
  rw [loose_count c m,change,price _ _ _ z,t1,t2,rem,len]
  exact (Nat.add_assoc _ _ _).symm

theorem limits (p : SetOf (Node l w)) (c : closed p)
    (positive : ∀ i, 0<w i) (z : Nat) (hz : z≤2) :
    (link l w).score p=z ↔ low (size (loose p)) (countAt p 1) (countAt p 2) z := by
  induction e : left p using Nat.strongRecOn generalizing p z with
  | ind n ih =>
    have avoid (x) (hx : low (size (loose p)) (countAt p 1) (countAt p 2) x) :
        (link l w).score p≤x := by
      apply Nat.le_of_not_gt
      intro gt
      obtain ⟨q,m,b⟩ := (rule _ _).2 x gt
      have u := closes c m
      have v := close (loose_free u)
      have l : x≤2 := by unfold low at hx; omega
      obtain ⟨r,h,d⟩ := project c positive m (by omega)
      have nextLow := (ih _ (e ▸ lowers m) q u x l rfl).mp b
      rw [d] at nextLow
      exact Small.changes h hx nextLow
    have actual (x : Nat) (h : (link l w).score p=x) (l : x≤2) :
        low (size (loose p)) (countAt p 1) (countAt p 2) x := by
      apply byContradiction
      intro bad
      have no (y : Nat) (a : y≤x) : ¬low (size (loose p)) (countAt p 1) (countAt p 2) y := by
        intro t
        have := avoid _ t
        exact bad ((show y=x by omega) ▸ t)
      obtain ⟨r,a,b,d,f⟩ := Small.find l no
      obtain ⟨q,m,u,v,j⟩ := select c d
      have u' := closes c m
      have t := ih _ (e ▸ lowers m) q u' x l rfl
      rw [j,u,v] at t
      exact changes m ((t.mpr f).trans h.symm)
    exact ⟨fun t => actual z t hz,fun t =>
      Small.unique (actual _ rfl (Nat.le_trans (avoid z t) hz)) t⟩

end
end StoneValues.Trees
