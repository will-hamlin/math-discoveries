import Weights
import Splits

/-! Project an actual turn to the active weights through six.
A turn opening a heavier branch has value at least seven. -/
namespace StoneValues.Trees
open Classical Graph Node Six
noncomputable section
variable {n l : Nat} {w : Fin n → Nat} {p q : SetOf (Node l w)}
variable {xs r d : List Nat}

def Brief (p : SetOf (Node l w)) (xs : List Nat) :=
  Names w (fun i => waiting p i ∧ w i≤6) xs

theorem light {P : SetOf (Fin n)} {c : Nat} (h : size (released l w P)≤c) :
    ∀ i, P i → w i≤c := by
  intro i b
  rw [←block_size l w i]
  exact Nat.le_trans (monotone (fun v u => ⟨i,b,u⟩)) h

theorem project_six (u : Unique w) (h : Brief p xs) (c : closed p)
    (m : (link l w).Move p q) (cap : size (loose q)≤6) :
    ∃ r d t, (r,d) ∈ splits xs ∧ legal (size (loose p)) t d ∧
      Brief q r ∧ size (loose q)=t+d.sum := by
  have z := loose_count c m
  have sm := light (P:=changedAt p q) (l:=l) (w:=w) (c:=6) (by omega)
  let mark := fun z => ∃ i, changedAt p q i ∧ w i=z
  obtain ⟨r,d,g,a,b⟩ := assign xs mark
  obtain ⟨nr,nd,_,_⟩ := apart h.1 g
  have names : Names w (changedAt p q) d := by
    refine ⟨h.1.sublist nd,?_⟩
    intro x
    rw [b]
    constructor
    · exact And.right
    · rintro ⟨i,t,rfl⟩
      exact ⟨(h.2 _).mpr ⟨i,⟨t.1,sm i t⟩,rfl⟩,i,t,rfl⟩
  have after : Brief q r := by
    refine ⟨h.1.sublist nr,?_⟩
    intro x
    rw [a,h.2]
    constructor
    · rintro ⟨⟨i,⟨t,s⟩,rfl⟩,nv⟩
      exact ⟨i,⟨fun f => nv ⟨i,⟨t,f⟩,rfl⟩,s⟩,rfl⟩
    · rintro ⟨i,⟨t,s⟩,rfl⟩
      refine ⟨⟨i,⟨fun f => t (m.1 _ f),s⟩,rfl⟩,?_⟩
      rintro ⟨j,t',e⟩
      exact t ((u _ _ e) ▸ t'.2)
  refine ⟨r,d,size (kept p q),g,?_,after,by rw [z,amount u names]⟩
  refine legal_iff.mpr ⟨monotone (fun _ t => t.1),?_⟩
  obtain ⟨v,t,j⟩ := step_exists m
  rcases site_cases c v (m.2.2 _ t j) with s|⟨i,rfl,f⟩
  · exact .inl (strict (fun _ u => u.1) (fun e => e.2 t) s)
  · have l := (names.2 _).mpr ⟨i,⟨f,t⟩,rfl⟩
    exact .inr (by intro e; rw [e] at l; contradiction)

theorem select_six (u : Unique w) (h : Brief p xs) (c : closed p)
    (g : (r,d) ∈ splits xs) {t : Nat} (lgt : legal (size (loose p)) t d) :
    ∃ q, (link l w).Move p q ∧ Brief q r ∧ size (loose q)=t+d.sum := by
  obtain ⟨sr,sd,both,notBoth⟩ := apart h.1 g
  obtain ⟨le,strict⟩ := legal_iff.mp lgt
  obtain ⟨K,hk,len⟩ := pick le
  let B := fun i => w i ∈ d
  have chosen : sub B (waiting p) := by
    intro i x
    obtain ⟨j,⟨a,_⟩,v⟩ := (h.2 _).mp (sd.subset x)
    exact (u _ _ v) ▸ a
  have names : Names w B d := by
    refine ⟨h.1.sublist sd,?_⟩
    intro z
    constructor
    · intro b
      obtain ⟨j,_,e⟩ := (h.2 _).mp (sd.subset b)
      exact ⟨j,show w j∈d from e ▸ b,e⟩
    · rintro ⟨i,a,rfl⟩; exact a
  let q := extend p K B
  have change : changedAt p q=B := by
    funext i
    apply propext
    constructor
    · rintro ⟨v,e⟩
      rcases e with m|⟨m,_⟩|⟨j,t,k⟩
      · exact (v m).elim
      · contradiction
      · cases k; exact t
    · exact fun x => ⟨chosen _ x,.inr (.inr ⟨i,x,rfl⟩)⟩
  have rem : kept p q=K := by
    funext v
    apply propext
    constructor
    · rintro ⟨a,b⟩
      exact byContradiction (fun z => b (.inr (.inl ⟨a,z⟩)))
    · intro x
      have a := hk v x
      refine ⟨a,?_⟩
      rintro (v|⟨_,v⟩|⟨_,_,rfl⟩)
      · exact (loose_free c _ a).1.1 v
      · exact v x
      · contradiction
  have m : (link l w).Move p q := by
    refine ⟨fun _ t => .inl t,?_,?_⟩
    · intro eq
      rcases strict with lt|nd
      · have eq' : kept p q=loose p := by
          rw [←eq]; funext v
          exact propext ⟨And.left,fun t => ⟨t,(loose_free c _ t).1.1⟩⟩
        rw [←rem,eq'] at len
        omega
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nd
        obtain ⟨i,b,_⟩ := (names.2 z).mp hz
        rw [←change,←eq] at b
        exact b.1 b.2
    · intro v t new
      rcases t with e|⟨f,_⟩|⟨i,s,rfl⟩
      · exact (new e).elim
      · exact (loose_free c _ f).1
      · exact ⟨new,hub,c.1,.inl rfl⟩
  refine ⟨q,m,⟨h.1.sublist sr,?_⟩,by rw [loose_count c m,rem,len,change,amount u names]⟩
  intro z
  constructor
  · intro y
    obtain ⟨i,⟨a,b⟩,rfl⟩ := (h.2 z).mp (sr.subset y)
    refine ⟨i,⟨?_,b⟩,rfl⟩
    intro e
    exact notBoth _ y (show B i from change ▸ (show changedAt p q i from ⟨a,e⟩))
  · rintro ⟨i,⟨v,z⟩,rfl⟩
    have all := (both _).mp ((h.2 _).mpr ⟨i,⟨fun f => v (m.1 _ f),z⟩,rfl⟩)
    exact all.resolve_right (fun b => v (.inr (.inr ⟨i,b,rfl⟩)))

end
end StoneValues.Trees
