import Shape
namespace Seven
set_option maxHeartbeats 1000000

def cut (n : Nat) := if n≤1 then n else 2+n%2
def small (r : Row) : Row := ⟨cut r.a,cut r.b,cut r.c,cut r.d,cut r.e⟩

theorem cap (n : Nat) : cut n ≤ 3 := by unfold cut; split <;> omega

def same (u v : Nat) : Prop := u%2=v%2 ∧ (u=0 ↔ v=0)

theorem clipped (n : Nat) : same n (cut n) := by
  unfold same cut; split <;> omega

theorem clipped_step (n j k : Nat) (h : k≤1) :
    (k≤n+j ↔ k≤cut n+j) ∧ same (n+j-k) (cut n+j-k) := by
  unfold same cut; split <;> omega

theorem same_tag {x y : Row}
    (a : same x.a y.a) (b : same x.b y.b) (c : same x.c y.c)
    (d : same x.d y.d) (e : same x.e y.e) : tag x=tag y := by
  unfold tag
  simp only [a.1,c.1,e.1,b.2,c.2,d.2,d.1]

theorem same_move {m : Row} {n : Nat} (h : valid m n) (x : Row) :
    ends x m = ends (small x) m := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := h
  have a := clipped_step x.a 0 m.a ha
  have b := clipped_step x.b m.a m.b hb
  have c := clipped_step x.c m.b m.c hc
  have d := clipped_step x.d m.c m.d hd
  have e := clipped_step x.e m.d m.e he
  simp only [Nat.add_zero] at a
  have v : ok x m ↔ ok (small x) m := by
    simp only [ok,small,a.1,b.1,c.1,d.1,e.1]
  have t : tag (sub x m) = tag (sub (small x) m) :=
    same_tag a.2 b.2 c.2 d.2 e.2
  unfold ends
  simp only [v,t]

theorem same_test (x : Row) : check x = check (small x) := by
  have eq : tag x=tag (small x) :=
    same_tag (clipped x.a) (clipped x.b) (clipped x.c) (clipped x.d) (clipped x.e)
  have m1 : ∀ m ∈ single, ends x m = ends (small x) m :=
    fun m hm => same_move (masks.1.mp hm) x
  have m2 : ∀ m ∈ double, ends x m = ends (small x) m :=
    fun m hm => same_move (masks.2.mp hm) x
  have b : same x.b (small x).b := clipped _
  have d : same x.d (small x).d := clipped _
  unfold check rowCheck
  rw [eq]
  split
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true]
    refine or_congr (exists_congr ?_) (and_congr (exists_congr ?_) (exists_congr ?_))
    · exact fun m => and_congr_right fun hm => by rw [m1 m hm]
    · exact fun m => and_congr_right fun hm => by rw [m2 m hm]
    · exact fun m => and_congr_right fun hm => by rw [m2 m hm]
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,
      decide_eq_true_eq, b.1,d.1,b.2,d.2]
    refine and_congr (and_congr ?_ ?_) (or_congr (or_congr (exists_congr ?_) Iff.rfl) Iff.rfl)
    · exact forall_congr' fun m => forall_congr' fun hm => by rw [m1 m hm]
    · exact forall_congr' fun m => forall_congr' fun hm => by rw [m2 m hm]
    · exact fun m => and_congr_right fun hm => by rw [m2 m hm]

end Seven
