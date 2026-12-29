import Geometry

/-! A ball around c contains c and its six neighbors. Its boundary consists
of the fifteen vertices at distance two. A winning third move always produces
a ball and one extra vertex on its boundary. -/
namespace CubeSix

def closed (s : Board) : Board := s ||| near s
def picture (c d : Square) : Board := closed (single c) ||| single d

def Shape (t : Board) : Prop :=
  ∃ c d : Square, has (boundary (closed (single c))) d ∧ t = picture c d

def Classification : Prop :=
  ∀ i : Square, ∀ s t : Board, Move (single i) s → Move s t → (¬Wins t ↔ Shape t)

/-- Canonical board after the second player chooses k of the six neighbors. -/
def setup (k : Nat) : Board :=
  match k with
  | 1 => 0x3
  | 2 => 0x7
  | 3 => 0x17
  | 4 => 0x117
  | 5 => 0x10117
  | _ => ball

def pairs : List Square := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]

/-- The center may shift to the opponent's stone if at most two were taken. -/
def shifted : Nat → List (Square × Square)
  | 1 => [(1,2),(1,4),(1,8),(1,16),(1,32)]
  | 2 => [(1,2),(2,1)]
  | _ => []

def choices (k : Nat) : List (Square × Square) :=
  ((pairs.filter fun i => (near (setup k)).getLsbD i.val).map fun i => (0,i)) ++ shifted k

def added (k : Nat) (p : Square × Square) : Board :=
  picture p.1 p.2 &&& ~~~(setup k)

def allowed (k : Nat) : List Board := (choices k).map (added k)

end CubeSix
