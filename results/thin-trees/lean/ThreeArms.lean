import Coins
import Sixteen
import Catalog

/-! On arms of length one, two and four, give all seven winning responses. -/
namespace StoneValues.Thin.Tiny
open Classical Graph
noncomputable section

def g : Rows 8 := fun i => match i.val with
  | 0 => [1,2,4]
  | 1 => [0]
  | 2 => [0,3]
  | 3 => [2]
  | 4 => [0,5]
  | 5 => [4,6]
  | 6 => [5,7]
  | _ => [6]

def data : Nat := 0x00000000000000000000000000000000000000000000000000000000000000000000000000000801000000000000000007f100000000000000000000000000000000000007d20000000000000000000000000000000000000ff00000000000000000000000000000000000000fd1000000000000000002030000000000001f100772000000000000000000000000000000001d2007530000000000000000000000000000000073300f710000000000000000000000000000000071400f520000000000000000070100000000000017200f300000000000000000000000000000000015500f1300000000000040300f00000000000000131003f000000000000000000000000000000000116003d300000000000010200c00000000000000000000f000000000000000000000000000000000000000d3000000000000000000c00000000000000000037300000000000000000000000000000000000003540000000000000810060200000000000007300330000000000000000000000000000000000540031100000000410030000e0100000000000000000030000000000000000000210000000000000000001700000000000000000000

def book : Book 43 := fun i => decode 4 ((data >>> (80*i.val)) % (2^80))

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 4096

theorem accepted : Checks g book := by
  unfold Checks
  decide +kernel
theorem pattern : Pattern g := by unfold Pattern; decide +kernel

def E := board g
def center : SetOf (Fin 8) := single 0
def reply (n : Fin 7) : Nat := [3,19,23,7,5,21,17][n.val]'(by change _<7; omega)
def result (n : Fin 7) := marks 8 (reply n)

theorem after_open : E.score center=7 := by
  have z := start accepted 0 (by decide +kernel)
  exact z.trans (by decide +kernel)

theorem degree : size (E.Ready center)=3 := by
  have a : (accessible g 1).Nodup :=
    List.Pairwise.filter _ (List.nodup_finRange _)
  have z : marks 8 1=center := one_mark (0 : Fin 8)
  unfold center E
  rw [show single (0 : Fin 8)=marks 8 1 from z.symm,same a (fun _ => turn)]
  decide +kernel

theorem answers (n : Fin 7) : E.Move center (result n) ∧ E.score (result n)=n.val := by
  have h : ∀ m : Fin 7, reply m ∈ runs g 1 ∧ find book (reply m)=m.val+1 := by
    decide +kernel
  have z : marks 8 1=center := one_mark (0 : Fin 8)
  have a := h n
  rw [←z]
  exact ⟨(transitions g _ _).mpr ⟨_,a.1,rfl⟩, (correct accepted _ (by omega :
    0<find book (reply n))).trans (by omega)⟩

theorem puzzle (n : Fin 7) (q : SetOf (Fin 8)) (m : Nat) :
    Wins E center n.val q m ↔ q=result n ∧ m=n.val := by
  obtain ⟨a,b⟩ := answers n
  have f : E.score center+1=2^size (E.Ready center) := by rw [degree,after_open]
  rw [select_dot (show n.val<E.score center by rw [after_open]; omega)]
  exact ⟨fun w => ⟨injective f w.1 a (w.2.1.trans b.symm),w.2.2⟩,
    by rintro ⟨rfl,rfl⟩; exact ⟨a,b,rfl⟩⟩

theorem five (q : SetOf (Fin 8)) (m : Nat) :
    Wins E center 5 q m ↔ q=marks 8 21 ∧ m=5 := puzzle 5 q m

end
end StoneValues.Thin.Tiny
