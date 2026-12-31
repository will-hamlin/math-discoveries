import Fold

namespace Seven.Five

set_option maxHeartbeats 1300000
def face (r : Row) : Board :=
  ⟨0,r.a,r.a+r.b,r.a+r.b+r.c,r.a+r.b+r.c+r.d,r.a+r.b+r.c+r.d+r.e⟩

def label (r : Row) : Bool :=
  r.b%2 == 0 && r.d%2 == 0 && r.a%2 == r.e%2

def win (r m : Row) := decide (ok r m) && label (sub r m)
def test (r : Row) := label r == !((single++double).any (win r))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem small_table : ∀ a b c d e : Fin 3,
    test ⟨a.val,b.val,c.val,d.val,e.val⟩ = true := by decide +kernel

def reduce (n : Nat) := if n=0 then 0 else 2-n%2
def copy (r : Row) : Row :=
  ⟨reduce r.a,reduce r.b,reduce r.c,reduce r.d,reduce r.e⟩

theorem lift (r : Row) : test r = true := by
  have le (n : Nat) : reduce n < 3 := by unfold reduce; split <;> omega
  have pos (n : Nat) : reduce n=0 ↔ n=0 := by unfold reduce; split <;> omega
  have par (n : Nat) : (reduce n)%2=n%2 := by unfold reduce; split <;> omega
  have base : test (copy r)=true :=
    small_table ⟨_,le _⟩ ⟨_,le _⟩ ⟨_,le _⟩ ⟨_,le _⟩ ⟨_,le _⟩
  have row : label r=label (copy r) := by simp only [copy,label,par]
  have step : ∀ m ∈ single++double, win r m = win (copy r) m := by
    intro m p
    have H : valid m 1 ∨ valid m 2 := by simpa only [List.mem_append,masks.1,masks.2] using p
    unfold valid at H
    have legal : ok r m ↔ ok (copy r) m := by
      have h1 := pos r.a
      have h2 := pos r.b
      have h3 := pos r.c
      have h4 := pos r.d
      have h5 := pos r.e
      simp only [ok,copy]; omega
    by_cases v : ok r m
    · have w := legal.mp v
      have sameLabel : label (sub r m) = label (sub (copy r) m) := by
        have ha := par r.a
        have hb := par r.b
        have hc := par r.c
        have hd := par r.d
        have he := par r.e
        simp only [ok,copy] at v w
        simp only [label,sub,copy]
        rw [show (r.b+m.a-m.b)%2=(reduce r.b+m.a-m.b)%2 by omega,
            show (r.d+m.c-m.d)%2=(reduce r.d+m.c-m.d)%2 by omega,
            show (r.a-m.a)%2=(reduce r.a-m.a)%2 by omega,
            show (r.e+m.d-m.e)%2=(reduce r.e+m.d-m.e)%2 by omega]
      simp only [win,decide_eq_true v,decide_eq_true w,sameLabel]
    · have z := mt legal.mpr v
      simp only [win,decide_eq_false v,decide_eq_false z,Bool.false_and]
  have all : (single++double).any (win r) = (single++double).any (win (copy r)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun m => and_congr_right fun hm => by rw [step m hm]
  unfold test at *
  rw [row,all]
  exact base

theorem lift_move {r m : Row} (p : m ∈ single++double) (q : ok r m) :
    moore (face r) (face (sub r m)) := by
  rw [List.mem_append,masks.1,masks.2] at p
  simp only [moore,face,sub,ordered,drops,weight,unit,valid,ok] at *
  omega

theorem complete {r : Row} {y : Board} (q : moore (face r) y) :
    ∃ m ∈ single++double, ok r m ∧ face (sub r m)=y := by
  rcases y with ⟨a,b,c,d,e,f⟩
  let m : Row := ⟨r.a-b,r.a+r.b-c,r.a+r.b+r.c-d,
    r.a+r.b+r.c+r.d-e,r.a+r.b+r.c+r.d+r.e-f⟩
  simp only [moore,face,drops,ordered,weight,unit] at q
  refine ⟨m,?_,?_,?_⟩
  · rw [List.mem_append,masks.1,masks.2]
    simp only [m,valid]; omega
  · simp only [m,ok]; omega
  · simp only [m,face,sub,Board.mk.injEq]; omega

theorem correct (r : Row) : loss (face r) ↔ label r = true := by
  induction eq : weight (face r) using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have child {m : Row} (p : m ∈ single++double) (v : ok r m) :
        loss (face (sub r m)) ↔ label (sub r m) = true := by
      have h := lift_move p v
      unfold moore at h
      exact ih _ (by omega) _ rfl
    have l := lift r
    simp only [test,beq_iff_eq] at l
    rw [loss,l]
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
      win,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro h ⟨m,p,v,w⟩
      exact h _ (lift_move p v) ((child p v).mpr w)
    · intro h y q w
      obtain ⟨m,p,v,rfl⟩ := complete q
      exact h ⟨m,p,v,(child p v).mp w⟩

end Seven.Five
