import Opening
namespace BluePins

/-- A legal opening leaves i pins to its left and removes d pins. -/
def Legal (m i d : Nat) : Prop := blue i ∧ (d=1 ∨ d=2) ∧ i+d≤120*m

def offset (r : Nat) : Nat :=
  match r with
  | 0 => 0
  | 1 => 6
  | 2 => 8
  | 3 => 30
  | _ => 36

def slot (r : Nat) : Nat :=
  match r with
  | 0 => 0
  | 6 => 1
  | 8 => 2
  | 30 => 3
  | _ => 4

def decode (t : Nat) := (120*(t/10)+offset (t%10/2), 1+t%2)
def encode (i d : Nat) := 10*(i/120) + 2*slot (i%120) + (d-1)

theorem pick : ∀ r : Fin 5, blue (offset r.val) ∧ offset r.val≤36 ∧
    slot (offset r.val)=r.val := by decide +kernel

theorem undo : ∀ i : Fin 120, blue i.val →
    slot i.val<5 ∧ offset (slot i.val)=i.val := by decide +kernel

theorem numbered {t m : Nat} (h : t<10*m) :
    Legal m (decode t).1 (decode t).2 ∧ encode (decode t).1 (decode t).2=t := by
  obtain ⟨col,small,eq⟩ := pick ⟨t%10/2,by omega⟩
  change offset (t%10/2) ≤ 36 at small
  change slot (offset (t%10/2))=t%10/2 at eq
  change blue (offset (t%10/2)) at col
  simp only [decode,encode,Legal]
  rw [show (120*(t/10)+offset (t%10/2))%120=offset (t%10/2) by omega,eq]
  unfold blue at *
  omega

theorem number {m i d : Nat} (h : Legal m i d) :
    encode i d<10*m ∧ decode (encode i d)=(i,d) := by
  obtain ⟨col,e,l⟩ := h
  have u := undo ⟨i%120,by omega⟩ (by change blue (i%120); unfold blue at *; omega)
  change slot (i%120)<5 ∧ offset (slot (i%120))=i%120 at u
  have f : encode i d %10/2=slot (i%120) := by unfold encode; omega
  unfold decode
  rw [f,u.2,Prod.mk.injEq]
  unfold encode
  omega

/-- Numbering from zero gives a bijection with the ten choices per block. -/
theorem count (m : Nat) :
    (∀ t, t<10*m → Legal m (decode t).1 (decode t).2) ∧
    (∀ i d, Legal m i d → ∃ t, t<10*m ∧ decode t=(i,d)) ∧
    (∀ u v, u<10*m → v<10*m → decode u=decode v → u=v) := by
  refine ⟨fun _ h => (numbered h).1, fun i d h => ⟨_,number h⟩,?_⟩
  intro u v h k e
  have a := (numbered h).2
  rw [e] at a
  exact a.symm.trans (numbered k).2

end BluePins
