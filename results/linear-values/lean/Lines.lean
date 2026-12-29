import Sets
import Pair

/-! Add one of ten missing edges to a six-vertex tree. Bits 0 through 5 are A through F. -/
namespace StoneValues.Linear.Coins
open Graph
noncomputable section

abbrev Dot := Fin 6
abbrev Added := Fin 10
abbrev Mask := Fin 64

def oldLines : List (Dot × Dot) := [(0,1),(0,2),(0,3),(2,4),(3,5)]
def choices : List (Dot × Dot) := [(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(4,5)]
def draw (e : Added) := choices[e.val]'(by change _<10; omega)

def linked (e : Added) (i j : Dot) : Bool :=
  let edges := draw e :: oldLines
  edges.contains (i,j) || edges.contains (j,i)

def game (e : Added) : Graph Dot := fun x y => linked e x y=true

def marked (a : Mask) (i : Dot) : Bool := a.val.testBit i.val
def dots (a : Mask) : SetOf Dot := fun x => marked a x=true
def first (i : Dot) : Mask := ⟨2^i.val%64,Nat.mod_lt _ (by decide)⟩
def words (e : Added) : Nat := match e.val with
  | 0 => 0x482932934dc2934184dc6612934dc0586a14dc6616a182a
  | 1 => 0x482932934dc2930584dc6a12934dc4186614dc6a166182a
  | 2 => 0x4a2902934d92930d84dc7212934dc05a6a04dc7216a504a
  | 3 => 0x4a2932904d929305a4dc6a02934dc0d87214dc6a572104a
  | 4 => 0x4a2932934d82904014dc7202934dc05a6a04dc7226a0801
  | 5 => 0x4a2932934d829305a4dc6a02904dc4017204dc6a0722801
  | 6 => 0x482932934d92930d84dc6612934dc0d86614dc721721048
  | 7 => 0x482932934d92930d84dc7212934dc4180614dc661721048
  | 8 => 0x482932934d92934184dc0612934dc0d87214dc721661048
  | _ => 0x482932934d92934184dc7222934dc4187224dc06106122b

def get (e : Added) (a : Mask) : Nat := (words e >>> (3*a.val)) % 8

def edgesOK (e : Added) (a b : Mask) : Bool :=
  decide ((∃ i, marked b i=true ∧ marked a i=false) ∧
    ∀ i, (marked a i=true → marked b i=true) ∧
     (marked b i=true → marked a i=true ∨ ∃ j, marked a j=true ∧ linked e i j=true))

theorem move (e : Added) (a b : Mask) :
    edgesOK e a b=true ↔ (game e).Move (dots a) (dots b) := by
  unfold edgesOK
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨⟨i,u,v⟩,h⟩
    refine ⟨fun x t => (h x).1 t,?_,?_⟩
    · intro eq
      have : marked a i=true := show dots a i from eq.symm ▸ (show dots b i from u)
      simp_all
    · intro x l r
      exact ⟨r,((h x).2 l).resolve_left r⟩
  · intro m
    obtain ⟨i,h,r⟩ := step_exists m
    refine ⟨⟨i,h,by simpa [dots] using r⟩,?_⟩
    intro x
    refine ⟨m.1 x,fun t => ?_⟩
    by_cases u : dots a x
    · exact .inl u
    · exact .inr (m.2.2 x t u).2

set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxRecDepth 65536

theorem all_lines :
    choices.Nodup ∧ (∀ i j : Dot, i<j →
      (((i,j) ∈ choices) ↔ ¬((i,j) ∈ oldLines))) ∧
    (∀ e : Added, (draw e).1<(draw e).2 ∧ draw e ∉ oldLines) ∧
    (∀ i j : Dot, i<j → (i,j) ∉ oldLines → ∃ e : Added, draw e=(i,j)) ∧
    (∀ e f : Added, draw e=draw f → e=f) := by
  decide +kernel

theorem code : ∀ a b c d e f : Bool, ∃ x : Mask, marked x 0=a ∧ marked x 1=b ∧
      marked x 2=c ∧ marked x 3=d ∧ marked x 4=e ∧ marked x 5=f := by decide +kernel

open Classical in
theorem state (p : SetOf Dot) : ∃ a, dots a=p := by
  obtain ⟨x,u,v,w,r,s,t⟩ := code (decide (p 0)) (decide (p 1)) (decide (p 2))
    (decide (p 3)) (decide (p 4)) (decide (p 5))
  refine ⟨x,?_⟩
  funext i
  have cases6 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := (by decide : ∀ x : Dot, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5) i
  rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dots,u,v,w,r,s,t]

theorem blank {i : Dot} : ¬dots 0 i := by
  have h : ∀ x, marked 0 x=false := by decide
  simp [dots,h]

theorem start (i : Dot) : dots (first i)=single i := by
  have h : ∀ x y, marked (first x) y=true ↔ y=x := by decide +kernel
  exact funext (fun j => propext (h i j))

end
end StoneValues.Linear.Coins
