import Bits
import Pieces

namespace LinkStones

def independent (p q : Pattern) : Bool :=
  (p.1 &&& near p.1 == p.1) && (q.1 &&& near q.1 == q.1) &&
  (zone p &&& zone q == 0) && (zone p &&& near q.1 == 0) &&
  (zone q &&& near p.1 == 0)

theorem join_ready (p q : Pattern) (a : Ready p) (b : Ready q)
    (h : independent p q = true) : Ready (merge p q) := by
  simp only [independent,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨np,nq⟩,d⟩,e⟩,f⟩ := h
  exact ready_merge a b np nq ⟨d,e,f⟩

end LinkStones
