import Join

/-! Connect the modules through one vertex, protecting low scores by fresh leaves. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V : Type} {G : Graph V} {k : Nat}

instance optCovered [Covered V] : Covered (Option V) where
  nodes := none :: (Covered.nodes (V:=V)).map some
  all v := by cases v <;> simp [Covered.all]

theorem order_opt (V : Type) [Covered V] : order (Option V)=1+order V := by
  have h := push_eq (f:=some) (fun _ _ e => Option.some.inj e) (fun _ : V => True)
  unfold order
  rw [←h,←unit (none : Option V)]
  apply add
  · rintro _ rfl ⟨_,_,e⟩; cases e
  · intro x; cases x <;> simp [push]

abbrev Net (V : Type) (k : Nat) := Option (Sum V (Fin (k+1)))
def home (k : Nat) (x : V) : Net V k := some (.inl x)
def bud (V : Type) (i : Fin (k+1)) : Net V k := some (.inr i)

def cone (G : Graph V) (k : Nat) : Graph (Net V k)
  | none,none => False
  | some _,none | none,some _ => True
  | some (.inl x),some (.inl y) => G x y
  | _,_ => False

theorem cone_simple (h : Simple G) (k : Nat) : Simple (cone G k) := by
  constructor
  · rintro (_|(_|_))
    · exact id
    · exact h.1 _
    · exact id
  · rintro (_|(_|_)) (_|(_|_)) <;> try rfl
    exact h.2 _ _

variable [Covered V]
theorem hub_high (G : Graph V) {q : SetOf (Net V k)} (n : q none)
    (u : ∀ i, ¬q (bud V i)) : k<(cone G k).score q := by
  have all : ∀ x, ¬(cone G k).Hidden q x := by
    rintro (_|a) t
    · exact t.1 n
    · exact t.2 ⟨none,n,trivial⟩
  rw [clear _ _ all]
  exact at_least (bud V (k:=k)) (by intro i j e; simpa [bud] using e) u

theorem original (G : Graph V) (k : Nat) (x : V) {z : Nat} (l : z≤k) :
    (cone G k).score (single (home k x))=z ↔ G.score (single x)=z := by
  have emb : Embed G (cone G k) (home k) :=
    ⟨by intro i j e; simpa [home] using e,fun _ _ => Iff.rfl⟩
  refine emb.open_at ?_ x l
  intro p _ q m no
  have u : ∀ j : Fin (k+1), ¬q (bud V j) := by
    intro i
    apply untouched m
    refine ⟨by simp [push,home,bud],?_⟩
    rintro ⟨_,⟨_,_,rfl⟩,a⟩
    exact a
  apply hub_high G _ u
  apply byContradiction; intro absent
  apply no
  rintro (_|(_|i)) d
  · contradiction
  · exact ⟨_,rfl⟩
  · exact False.elim (u i d)

theorem leaf_zero (u : 1≤k) (G : Graph V) (i : Fin (k+1)) :
    (cone G k).score (single (bud V i))=0 := by
  have a : (cone G k).Ready (single (bud V i)) none :=
    ⟨by simp [single,bud],bud V i,rfl,trivial⟩
  have per : ∀ x, (cone G k).Ready (single (bud V i)) x → x=none := by
    rintro (_|(_|_)) ⟨_,_,(e : _=bud V i),h⟩ <;> subst_vars <;> first | rfl | exact False.elim h
  rw [one_choice a per]
  let p := take (single (bud V i)) (single none)
  have full : ∀ x, ¬(cone G k).Hidden p x := by
    rintro (_|x) a
    · exact a.1 (.inr rfl)
    · exact a.2 ⟨none,.inr rfl,trivial⟩
  have big : 0<left p := by
    apply pos.mpr
    let j : Fin (k+1) := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have e : j≠i := by intro e; have l := congrArg Fin.val e; unfold j at l; split at l <;> simp only at l <;> omega
    exact ⟨bud V j,by simp [vacant,p,take,single,bud,e]⟩
  rw [if_neg (show (cone G k).score p≠0 by rw [clear _ _ full]; omega)]

def Universal (E : Graph V) (v : V) := ∀ x, x≠v → E x v

def Realizes (k : Nat) :=
  ∃ (W : Type) (_ : Covered W) (E : Graph W) (v : W),
    Simple E ∧ Universal E v ∧ E.value=k ∧ order W≤310*k

theorem connect (u : 1≤k) {cost : Nat} (h : Offers 0 k k cost)
    (budget : cost+3*(k+2)≤930*k) : Realizes k := by
  obtain ⟨V,c,G,s,t,r,w⟩ := h
  refine ⟨Net V k,optCovered,cone G k,none,cone_simple s _,?_,?_,?_⟩
  · rintro (_|a) e
    · contradiction
    · trivial
  · apply (opening _).unique
    constructor
    · rintro ⟨(_|(_|i)),e⟩
      · have a := hub_high (k:=k) G (q:=single none) rfl (by simp [single,bud])
        omega
      · exact r ⟨_,(original G k _ (Nat.le_refl k)).mp e⟩
      · change (cone G k).score (single (bud V i))=k at e
        rw [leaf_zero u] at e; omega
    · intro z lt
      obtain ⟨v,e⟩ := w z (Nat.zero_le _) lt
      exact ⟨home k v,(original G k _ (by omega : z≤k)).mpr e⟩
  · unfold Net
    rw [order_opt,order_plus,order_fin]
    omega

end
end StoneValues.Linear
