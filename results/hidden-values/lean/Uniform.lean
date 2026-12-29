import Packets
import Scale
import Value

/-! Exact value and exact saturation threshold with r identical copies of each bonus. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {p q s : SetOf V}
variable {r : Nat} {x y z : V}

def forecast (E : Graph V) (p : SetOf V) (r : Nat) :=
  scaled r (size (E.Hidden p)/r) (size (E.Free p)) (left p)

theorem can_reach (a : Complete E p r) {k : Nat} (l : k<forecast E p r) :
    ∃ q, E.Move p q ∧ forecast E q r=k := by
  unfold forecast at l
  have posr := a.1.positive
  have n := divisible a
  by_cases t : k<size (E.Hidden p)
  · obtain ⟨j,d,w,v,h,b,c,e⟩ := choose_count posr (by rw [n]; assumption) l
    obtain ⟨q,m,g,f⟩ := prescribe a w v h b
    exact ⟨_,m,by rw [forecast,g,f,scaled,if_neg (by omega),e]⟩
  · have long : size (E.Hidden p)/r≤tri (size (E.Free p)/r) := by
      apply Nat.le_of_not_gt; intro u
      rw [scaled,if_neg (by omega)] at l
      have d := fits posr u
      omega
    rw [scaled,if_pos long] at l
    obtain ⟨q,m,g,b⟩ := big_move (fun h f => h/r≤tri (f/r))
      (fun i j z => Nat.le_trans (Nat.div_le_div_right i)
        (Nat.le_trans z (increasing (Nat.div_le_div_right j))))
      (fun _ => by simp) _ _ (accessible a) long k (by omega) l
    exact ⟨_,m,by rw [forecast,scaled,if_pos b,g]⟩

theorem avoided (a : Complete E p r) (m : E.Move p q) :
    forecast E p r ≠ forecast E q r := by
  have ar := a.1.positive
  have hp := split_sizes E p
  have hq := split_sizes E q
  have v := left_over m
  have w := monotone (newly a.1.separate m)
  have d := lowers m
  have np := divisible a
  have nq := divisible (complete_next a m)
  unfold forecast scaled
  split
  · split
    · omega
    · next l =>
      have := fits ar (Nat.lt_of_not_ge l)
      omega
  · next b =>
    have s := fits ar (Nat.lt_of_not_ge b)
    split
    · omega
    · next c =>
      intro e
      have z : size (E.Hidden p)/r≤size (E.Hidden q)/r+size (E.Free q)/r := by
        have y := Nat.div_le_div_right (c:=r)
          (show size (E.Hidden p)≤size (E.Free q)+size (E.Hidden q)/r*r by omega)
        rw [Nat.add_mul_div_right _ _ ar] at y
        omega
      have l := Nat.div_le_div_right (c:=r) (show size (E.Hidden q)≤size (E.Hidden p) by omega)
      obtain ⟨g,f⟩ := decode_band ar l z (Nat.lt_of_not_ge c) e
      rw [g,nq] at np
      have none : size (gains E p q)=0 := by omega
      have free : sub (fresh p q) (E.Free p) := by
        apply byContradiction; intro no
        obtain ⟨x,o⟩ := (active m).mp no
        exact zero.mp none _ o
      have n := (no_change (r:=1) m free).2
      obtain ⟨x,g⟩ := step_exists m
      have : 0<size (fresh p q) := pos.mpr ⟨x,g⟩
      omega

theorem grouped_value (a : Complete E p r) : E.score p=forecast E p r := by
  induction eq : left p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have child {q} (m : E.Move p q) : E.score q=forecast E q r :=
      ih _ (eq ▸ lowers m) (complete_next a m) rfl
    apply (rule E p).unique
    constructor
    · rintro ⟨q,m,e⟩
      exact avoided a m (e.symm.trans (child m))
    · intro k h
      obtain ⟨q,m,e⟩ := can_reach a h
      exact ⟨q,m,(child m).trans e⟩

theorem grouped_maximum (a : Complete E p r) :
    E.score p=left p ↔ size (E.Hidden p)/r≤tri (size (E.Free p)/r) := by
  rw [grouped_value a,forecast,scaled]
  split
  · simp_all
  · next b =>
    have u := fits a.1.positive (Nat.lt_of_not_ge b)
    rw [divisible a] at u
    have := split_sizes E p
    omega

end
end StoneValues.HiddenGame
