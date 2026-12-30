import Bank

/-! Choosing which singletons to leave gives Pascal's triangle.
A succession of larger piles doubles each block of equal counts. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

/-- If all piles have size zero or one, every pick has the same property. -/
theorem bits_pick (e : odds x=x.sum) (p : Pick x y) : odds y=y.sum := by
  rcases p with rfl|h
  · exact e
  · have a := stats h
    have b := counts y
    omega

theorem bits_full (e : odds x=x.sum) : g x=x.sum := by
  induction q : x.sum using Nat.strongRecOn generalizing x with
  | ind h ih =>
    have u := (rule x).2
    by_cases w : g x=h
    · exact w
    have l := counts x
    obtain ⟨y,t,p,r⟩ := select_step x (h-g x) 0 (by omega) (by omega) (by omega)
    have a := ih y.sum (by omega) (x:=y) (bits_pick e (.inr t)) rfl
    have d := diff t
    omega

theorem smaller (e : odds x=x.sum) (n : Nat) :
    ways (1::x) (n+1)=ways x n+ways x (n+1) := by
  unfold ways
  rw [tally,← tally_add]
  apply tally_ext
  intro y p
  have d := bits_pick e p
  have b := bits_full d
  have l := bits_full (x:=1::y) (by simp [odds,d])
  have r := bits_full (x:=0::y) (by simp [odds,d])
  simp only [List.sum_cons] at l r
  change (if g (1::y)=n+1 then 1 else 0)+(if g (0::y)=n+1 then 1 else 0)=
    (if g y=n then 1 else 0)+(if g y=n+1 then 1 else 0)
  rw [l,r,b]
  simp [Nat.add_comm 1]

/-- Pascal's recursion, with zero outside the triangle. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | a+1, b+1 => choose a b+choose a (b+1)

abbrev singles (m : Nat) := List.replicate m 1

theorem single_size (m : Nat) : odds (singles m)=m ∧ (singles m).sum=m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    change odds (1::singles m)=_ ∧ (1::singles m).sum=_
    simp only [odds,List.sum_cons]; omega

theorem single_ways (m n : Nat) : ways (singles m) n=choose m n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ways_zero _
    | succ n =>
      change (if g []=n+1 then 1 else 0)=0
      simp [empty]
  | succ m ih =>
    cases n with
    | zero => exact ways_zero _
    | succ n =>
      have a := single_size m
      change ways (1::singles m) (n+1)=_
      rw [smaller (a.1.trans a.2.symm), ih, ih, choose]

theorem full_step (e : g x=x.sum) : g ((x.sum+1)::x)=x.sum+1+x.sum := by
  have p := pair x x.sum (by omega)
  have v := (rule (x.sum::x)).2
  rw [List.sum_cons] at v
  omega

def build (m : Nat) : Nat → List Nat
  | 0 => singles m
  | k+1 => ((build m k).sum+1)::build m k

theorem size (m k : Nat) :
    (build m k).sum+1=(m+1)*2^k ∧ g (build m k)=(build m k).sum := by
  induction k with
  | zero =>
    have e := single_size m
    exact ⟨by simp [build,e.2], bits_full (e.1.trans e.2.symm)⟩
  | succ k ih =>
    rw [build,List.sum_cons,Nat.pow_succ,← Nat.mul_assoc]
    exact ⟨by omega,full_step ih.2⟩

theorem distribution (m k b : Nat) : ways (build m k) b=choose m (b/2^k) := by
  induction k generalizing b with
  | zero => simpa [build] using single_ways m b
  | succ k ih =>
    rw [build, twice (Nat.lt_succ_self _),ih,Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul]

theorem pascal (m k b : Nat) (h : b+1<(m+1)*2^k) :
    winCount (build m k) b=choose m (b/2^k) := by
  have e := size m k
  have c := count (build m k) b
  rw [distribution,if_neg (by omega),if_neg (by omega)] at c
  omega

theorem last (m k b : Nat) (h : b+1=(m+1)*2^k) :
    loses (build m k) b := by
  have e := size m k
  rw [balance]; omega

theorem above (m k b : Nat) (h : (m+1)*2^k≤b) :
    Wins (build m k) b y a ↔ y=build m k ∧ a+1=(m+1)*2^k := by
  have e := size m k
  unfold Wins
  rw [balance]
  constructor
  · rintro ⟨(⟨p,rfl⟩|⟨rfl,r⟩),d⟩
    · have l := down p
      have v := (rule y).2
      omega
    · exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,q⟩
    exact ⟨.inr ⟨rfl,by omega⟩,by omega⟩

end
end PileCodes
