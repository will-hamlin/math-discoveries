import Cazenave.RankBoundsQuestion

/-! A chain of complete bipartite graphs. Index s means s+1 blocks.
The connectors z link consecutive X sides. In the odd-rank variant,
w joins both sides of block zero and the first connector, if present. -/
namespace RankBounds.Chain
open SimpleGraph
open scoped Classical
noncomputable section

abbrev Block (s : ℕ) := Fin (s+1)
abbrev Vertex (s k t : ℕ) :=
  (Block s × Fin k) ⊕ ((Block s × Fin k) ⊕ (Fin s ⊕ Fin t))

variable {s k t : ℕ}

def x (i : Block s) (a : Fin k) : Vertex s k t := .inl (i,a)
def y (i : Block s) (a : Fin k) : Vertex s k t := .inr (.inl (i,a))
def z (j : Fin s) : Vertex s k t := .inr (.inr (.inl j))
def w (l : Fin t) : Vertex s k t := .inr (.inr (.inr l))

def edge : Vertex s k t → Vertex s k t → Prop
  | .inl (i,_), .inr (.inl (j,_)) => i = j
  | .inl (i,_), .inr (.inr (.inl j)) => i = j.castSucc ∨ i = j.succ
  | .inl (i,_), .inr (.inr (.inr _)) => i = 0
  | .inr (.inl (i,_)), .inr (.inr (.inr _)) => i = 0
  | .inr (.inr (.inl j)), .inr (.inr (.inr _)) => j.castSucc = 0
  | _, _ => False

def graph (s k t : ℕ) : SimpleGraph (Vertex s k t) where
  Adj u v := edge u v ∨ edge v u
  symm := by constructor; exact fun _ _ h => Or.symm h
  loopless := by
    constructor
    rintro (⟨i,a⟩ | (⟨i,a⟩ | (j|l))) <;> simp [edge]

variable [NeZero k]

scoped instance vertexNontrivial : Nontrivial (Vertex s k t) :=
  ⟨x 0 0,y 0 0,by simp [x,y]⟩

theorem connected : (graph s k t).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨x 0 0,?_⟩
  have step (i : Block s) : (graph s k t).Reachable (x 0 0) (x i 0) := by
    induction i using Fin.induction with
    | zero => exact Reachable.refl _
    | succ j ih =>
      have f : (graph s k t).Adj (x j.castSucc 0) (z j) := by simp [graph,x,z,edge]
      have g : (graph s k t).Adj (z j) (x j.succ 0) := by simp [graph,x,z,edge]
      exact (ih.trans f.reachable).trans g.reachable
  have right (i : Block s) (a : Fin k) :
      (graph s k t).Reachable (x 0 0) (y i a) := by
    have h : (graph s k t).Adj (x i 0) (y i a) := by simp [graph,x,y,edge]
    exact (step i).trans h.reachable
  rintro (⟨i,a⟩ | (⟨i,a⟩ | (j|l)))
  · have h : (graph s k t).Adj (y i 0) (x i a) := by simp [graph,x,y,edge]
    exact (right i 0).trans h.reachable
  · exact right i a
  · have h : (graph s k t).Adj (x j.castSucc 0) (z j) := by simp [graph,x,z,edge]
    exact (step j.castSucc).trans h.reachable
  · have h : (graph s k t).Adj (x 0 0) (w l) := by simp [graph,x,w,edge]
    exact h.reachable

end
end RankBounds.Chain
