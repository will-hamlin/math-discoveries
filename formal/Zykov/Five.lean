import Zykov.Complement

/-! A four-cycle or five-cycle of independent blocks, with the first vertex
complete to blocks one and four. Indices run from zero to four. -/

namespace Zykov
open Finset

def five (a b c d e : ℤ) (i : Fin 5) : ℤ :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

lemma index5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

lemma sum5 (f : Fin 5 → ℤ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have eq : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  rw [eq]
  simp [add_assoc]

/-- In cyclic order the counts are u,v,w,z,t. The optional edge 3–0 has
count r, and r and z cannot both be positive. -/
def bands (u v w r z t : ℤ) (i : Fin 5) : Fin 5 → ℤ :=
  match i.val with
  | 0 => five 0 u 0 r t
  | 1 => five u 0 v 0 0
  | 2 => five 0 v 0 w 0
  | 3 => five r 0 w 0 z
  | _ => five t 0 0 z 0

def pattern5 (b : Bool) :=
  bands 1 1 1 (if b then 0 else 1) (if b then 1 else 0) 1

set_option maxHeartbeats 800000 in
lemma pattern5_free : ∀ b, triangleFree (pattern5 b) univ := by
  unfold triangleFree
  decide

variable {u v w r z t : ℤ}

lemma bands_free (alt : r = 0 ∨ z = 0) :
    ∀ i j k, bands u v w r z t i j ≠ 0 → bands u v w r z t i k ≠ 0 →
      bands u v w r z t j k ≠ 0 → False := by
  let b : Bool := decide (r = 0)
  have ok : ∀ i j, bands u v w r z t i j ≠ 0 → pattern5 b i j = 1 := by
    intro i j
    rcases index5 i with rfl|rfl|rfl|rfl|rfl <;>
      rcases index5 j with rfl|rfl|rfl|rfl|rfl <;>
      first | exact fun _ => rfl | exact fun h => (h rfl).elim | (simp [pattern5,bands,five,b] <;> grind)
  intro i j k e f g
  exact pattern5_free b i (mem_univ _) j (mem_univ _) k (mem_univ _)
    (ok i j e) (ok i k f) (ok j k g)

lemma bands_sym (u v w r z t : ℤ) : sym (bands u v w r z t) := by
  intro i j
  rcases index5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases index5 j with rfl|rfl|rfl|rfl|rfl <;> rfl

lemma bands_diag (u v w r z t : ℤ) : hollow (bands u v w r z t) := by
  intro i
  rcases index5 i with rfl|rfl|rfl|rfl|rfl <;> rfl

structure Scheme (a b c d e v w r z k : ℤ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  bc : 0 ≤ v ∧ v ≤ b*c
  cd : 0 ≤ w ∧ w ≤ c*d
  da : 0 ≤ r ∧ r ≤ d*a
  de : 0 ≤ z ∧ z ≤ d*e
  alt : r = 0 ∨ z = 0
  degA : a*b + r + a*e = a*k
  degB : a*b + v = b*k
  degC : v + w = c*k
  degD : r + w + z = d*k
  degE : a*e + z = e*k

variable {a b c d e k : ℤ}

lemma Scheme.nn (h : Scheme a b c d e v w r z k) (i : Fin 5) :
    0 ≤ five a b c d e i := by
  rcases index5 i with rfl|rfl|rfl|rfl|rfl
  · exact h.a0
  · exact h.b0
  · exact h.c0
  · exact h.d0
  · exact h.e0

lemma Scheme.degree (h : Scheme a b c d e v w r z k) (i : Fin 5) :
    row (bands (a*b) v w r z (a*e)) i = five a b c d e i * k := by
  rw [row,sum5]
  rcases index5 i with rfl|rfl|rfl|rfl|rfl <;>
    simp [five,bands]
  all_goals first | exact h.degA | exact h.degB | exact h.degC | exact h.degD | exact h.degE

lemma Scheme.cap (h : Scheme a b c d e v w r z k) (i j : Fin 5) :
    0 ≤ bands (a*b) v w r z (a*e) i j ∧
      bands (a*b) v w r z (a*e) i j ≤ five a b c d e i * five a b c d e j := by
  have z0 := mul_nonneg (h.nn i) (h.nn j)
  have ab := mul_nonneg h.a0 h.b0
  have ae := mul_nonneg h.a0 h.e0
  rcases index5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases index5 j with rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | exact ⟨le_rfl,z0⟩
    | exact h.bc
    | exact h.cd
    | exact h.da
    | exact h.de
    | exact ⟨ab,le_rfl⟩
    | exact ⟨ae,le_rfl⟩
    | rw [mul_comm (five _ _ _ _ _ _)]; first
      | exact h.bc
      | exact h.cd
      | exact h.da
      | exact h.de
      | exact ⟨ab,le_rfl⟩
      | exact ⟨ae,le_rfl⟩

end Zykov
