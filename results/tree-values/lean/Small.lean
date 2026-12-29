import Std

/-! A closed description of just the three smallest post-center values.
f counts free vertices. a and b count unopened branches with one
and two tips. Opening a larger branch leaves at least three free sites. -/
namespace StoneValues.Small

def low (f a b z : Nat) :=
  (z=0 ∧ f=0) ∨ (z=1 ∧ f=1 ∧ a%2=0) ∨
  (z=2 ∧ ((f=1 ∧ a%2=1 ∧ (a≠1 ∨ b%2=1)) ∨ (f=2 ∧ a=0 ∧ b%2=0)))

/-- Keep r old free sites, c one-tip branches and d two-tip branches. -/
def possible (f a b r c d : Nat) :=
  r≤f ∧ c≤a ∧ d≤b ∧ (r<f ∨ c<a ∨ d<b)

def now (a b r c d : Nat) := r+(a-c)+2*(b-d)

variable {f a b r c d z : Nat}

theorem changes (h : possible f a b r c d)
    (u : low f a b z) : ¬low (now a b r c d) c d z := by
  unfold possible at h
  unfold low at u ⊢
  unfold now
  omega

theorem first (h : 0<f) : ∃ r c d, possible f a b r c d ∧ low (now a b r c d) c d 0 :=
  ⟨0,a,b,by unfold possible low now; omega⟩

theorem second (h : 0<f) (e : ¬low f a b 1) :
    ∃ r c d, possible f a b r c d ∧ low (now a b r c d) c d 1 := by
  unfold low at e
  by_cases even : a%2=0
  · exact ⟨1,a,b,by unfold possible low now; omega⟩
  · exact ⟨0,a-1,b,by unfold possible low now; omega⟩

theorem third (h : 0<f) (e : ¬low f a b 1) (v : ¬low f a b 2) :
    ∃ r c d, possible f a b r c d ∧ low (now a b r c d) c d 2 := by
  unfold low at e v
  by_cases x : a=0
  · by_cases u : b%2=0
    · exact ⟨2,a,b,by unfold possible low now; omega⟩
    · exact ⟨0,a,b-1,by unfold possible low now; omega⟩
  by_cases y : a%2=1
  · by_cases u : a=1 ∧ b%2=0
    · exact ⟨1,a-1,b,by unfold possible low now; omega⟩
    · exact ⟨1,a,b,by unfold possible low now; omega⟩
  by_cases u : a=2 ∧ b%2=0
  · exact ⟨0,a-2,b,by unfold possible low now; omega⟩
  · exact ⟨0,a-1,b,by unfold possible low now; omega⟩

theorem find (h : z≤2) (e : ∀ x, x≤z → ¬low f a b x) :
    ∃ r c d, possible f a b r c d ∧ low (now a b r c d) c d z := by
  have l := e 0 (by omega)
  have p : 0<f := by unfold low at l; omega
  have t : z=0 ∨ z=1 ∨ z=2 := by omega
  rcases t with rfl|rfl|rfl
  · exact first p
  · exact second p (e 1 (by omega))
  · exact third p (e 1 (by omega)) (e 2 (by omega))

theorem unique {x y : Nat} (u : low f a b x) (v : low f a b y) : x=y := by
  unfold low at *
  omega

end StoneValues.Small
