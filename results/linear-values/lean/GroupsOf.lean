import Multiplicity
import Charges
import SmallForms

/-! Group small attached trees by shape. Keep every other neighbor distinct. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

structure Policy where
  mult : Nat
  names : List Form
  clean : names.Nodup
  complete : ∀ z : Form, z.count+1<mult → z ∈ names
  fee : Form → Nat
  rule : ∀ z, z ∈ names → ∀ m : Nat, (1+m)^mult≤2^(fee z+(z.count+1)*m)

def six : Policy := ⟨6,forms 4,fees.1,fun z h => (forms_all _ _).mpr (by omega),extra,copies⟩

namespace Roots
variable {V : Type} [Covered V] (F : Roots V) (A : SetOf V)

variable (v : V) (D : Policy)

def tiny (y : V) := F.child v y ∧ ¬F.live A y ∧ (F.shape y).count+1<D.mult
def group (z : Form) (y : V) := F.tiny A v D y ∧ F.shape y=z
def heavy (y : V) := F.child v y ∧ ¬F.tiny A v D y
def up (y : V) := F.parent v=some y

def groups : List (SetOf V) :=
  F.up v :: ((elems (F.heavy A v D)).map single ++ D.names.map (F.group A v D))

omit [Covered V] in
theorem up_one {x y : V} (a : F.up v x) (b : F.up v y) : x=y :=
  Option.some.inj (a.symm.trans b)

omit [Covered V] in
theorem up_not {x : V} (a : F.up v x) (b : F.child v x) : False := by
  have l := F.level_up b
  have h := F.rises v x a
  omega

theorem classes : F.Classes v (F.groups A v D) := by
  constructor
  · intro x e
    rcases e with r|r
    · have u : F.child v x := r
      by_cases t : F.tiny A v D x
      · refine ⟨F.group A v D (F.shape x),?_,t,rfl⟩
        exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨_,D.complete _ t.2.2,rfl⟩))))
      · refine ⟨single x,?_,rfl⟩
        exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨_,inside.mpr ⟨u,t⟩,rfl⟩))))
    · exact ⟨F.up v,List.mem_cons.mpr (.inl rfl),r⟩
  · intro B m i j a b ne
    rcases List.mem_cons.mp m with e|e
    · subst B; exact False.elim (ne (F.up_one v a b))
    rcases List.mem_append.mp e with c|c
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp c
      exact False.elim (ne ((show i=x from a).trans (Eq.symm b)))
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp c
    have eq := a.2.trans b.2.symm
    refine ⟨⟨a.1.1,b.1.1,eq⟩,?_⟩
    intro C t
    rcases List.mem_cons.mp t with e|e
    · subst C
      exact ⟨fun h => (F.up_not v h a.1.1).elim,fun h => (F.up_not v h b.1.1).elim⟩
    rcases List.mem_append.mp e with s|s
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp s
      have y := (inside.mp h).2
      exact ⟨fun l => (y ((show i=x from l) ▸ a.1)).elim,
        fun l => (y ((show j=x from l) ▸ b.1)).elim⟩
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp s
      exact ⟨fun d => ⟨b.1,eq.symm.trans d.2⟩,fun d => ⟨a.1,eq.trans d.2⟩⟩

theorem up_cap : 1+size (F.up v)≤2 := by
  by_cases a : ∃ x, F.up v x
  · obtain ⟨x,t⟩ := a
    have c : size (F.up v)≤size (single x) := monotone (fun _ s => F.up_one v s t)
    rw [show size (single x)=1 from unit x] at c; omega
  · have u := zero.mpr (show ∀ x, ¬F.up v x from fun x t => a ⟨x,t⟩)
    omega

def charge (x : V) := (if F.live A x then D.mult else 0)+F.wt A x

theorem accounted : mass (F.child v) (F.charge A D)=D.mult*F.along A v+F.bill A v := by
  unfold charge along bill
  rw [mass_add,←indicator]
  have a : (fun x => if F.live A x then D.mult else 0) =
      (fun x => D.mult*(if F.live A x then 1 else 0)) := by funext x; split <;> simp
  rw [a,mass_times]

theorem big_bill : D.mult*size (F.heavy A v D)≤mass (F.heavy A v D) (F.charge A D) := by
  rw [←mass_const]
  apply mass_le
  intro x u
  unfold charge wt
  split
  · omega
  · next s =>
    have e : ¬(F.shape x).count+1<D.mult := fun t => u.2 ⟨u.1,s,t⟩
    omega

end Roots

end
end StoneValues.Linear.Wood
