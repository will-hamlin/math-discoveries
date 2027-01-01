import Duration
namespace Nested
set_option maxHeartbeats 2500000

/-- Add the contribution of a block of colors. The last (least restricted)
color gets an additional t units. -/
def layer (t : Nat) : Board → Board
  | [] => []
  | (n,d)::x => (n+t*(d+1),d)::layer t x

def shift (t : Nat) : Board → Board
  | [] => []
  | (n,d)::x =>
    (n+t*(d+1)+(if x=[] then t else 0),d)::shift t x

theorem layer_info (t : Nat) (x : Board) :
    cap (layer t x)=cap x ∧ mass (layer t x)=mass x+t*cap x ∧
      (layer t x).length=x.length := by
  induction x with
  | nil => simp [cap,layer,mass]
  | cons i x ih =>
    obtain ⟨n,d⟩ := i
    simp only [layer,cap,mass,List.length_cons,Nat.mul_add] at *;omega

theorem shift_info (t : Nat) (x : Board) :
    cap (shift t x)=cap x ∧ mass (shift t x)=mass x+t*cap x+(if x=[] then 0 else t) ∧
      (shift t x).length=x.length := by
  induction x with
  | nil => simp [cap,shift,mass]
  | cons i x ih =>
    obtain ⟨n,d⟩ := i
    simp only [shift,cap,mass,List.length_cons,List.cons_ne_nil,if_false,Nat.mul_add] at *
    by_cases p : x=[] <;> simp only [p,if_true,if_false] at ih ⊢ <;> omega

theorem shift_split (t : Nat) (a b : Board) :
    ∃ u,shift t (a++b)=u++shift t b ∧ u.length=a.length ∧ cap u=cap a ∧
      mass u=mass a+t*cap a+(if a≠[] ∧ b=[] then t else 0) := by
  by_cases e : b=[]
  · subst b
    have z := shift_info t a
    refine ⟨shift t a,by simp [shift],z.2.2,z.1,?_⟩
    rw [z.2.1];by_cases v : a=[] <;> simp [v]
  have h : shift t (a++b)=layer t a++shift t b := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      obtain ⟨n,d⟩ := i
      simp [shift,layer,ih,e]
  have z := layer_info t a
  exact ⟨_,h,z.2.2,z.1,by simp [z.2.1,e]⟩

theorem shift_back {t : Nat} {x u v : Board} (h : shift t x=u++v) :
    ∃ a b,x=a++b ∧ u.length=a.length ∧ cap u=cap a ∧
      mass u=mass a+t*cap a+(if a≠[] ∧ b=[] then t else 0) ∧ v=shift t b := by
  let a := x.take u.length
  let b := x.drop u.length
  have e : x=a++b := (List.take_append_drop _ _).symm
  obtain ⟨w,q,l,c,m⟩ := shift_split t a b
  have f := (shift_info t x).2.2
  rw [h,List.length_append] at f
  have g : u.length=w.length := by rw [l];simp only [a,List.length_take];omega
  rw [← e,h] at q
  have := List.append_inj_left q g
  subst w
  exact ⟨a,b,e,l,c,m,List.append_cancel_left q⟩

theorem div_add (t v d : Nat) (up : Bool) :
    divide up (v+t*(d+1)) d=divide up v d+t := by
  unfold divide
  rw [Nat.add_right_comm v, Nat.add_mul_div_right _ _ (by omega : 0<d+1)]

theorem level_shift (up : Bool) (t : Nat) (x : Board) (h : x≠[]) :
    level up (shift t x)=level up x+t := by
  induction e : x.length using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have transport (a b u : Board) (eq : x=a++b) (l : a≠[]) (c : cap u=cap a)
        (m : mass u=mass a+t*cap a+(if a≠[] ∧ b=[] then t else 0)) :
        divide up (mass u+level up (shift t b)) (cap u)=
          divide up (mass a+level up b) (cap a)+t := by
      have r : mass u+level up (shift t b)=mass a+level up b+t*(cap a+1) := by
        rw [m,Nat.mul_add,Nat.mul_one]
        by_cases y : b=[]
        · subst b;simp [shift,l];omega
        · rw [ih _ (by rw [← e,eq];exact smaller l _) b y rfl,if_neg (by simp [y])];omega
      rw [c,r,div_add]
    apply Nat.le_antisymm
    · have q := size_ne h (shift_info t x).2.2.symm
      obtain ⟨u,v,s,w,g⟩ := attains up _ q
      obtain ⟨a,b,k,l,c,m,rfl⟩ := shift_back s
      have a0 := size_ne w l
      rw [g,transport a b u k a0 c m]
      exact Nat.add_le_add_right (k.symm ▸ level_bound up a b a0) _
    · obtain ⟨a,b,k,w,g⟩ := attains up _ h
      obtain ⟨u,s,l,c,m⟩ := shift_split t a b
      have a0 := size_ne w l.symm
      have q := level_bound up u (shift t b) a0
      rw [← s,← k,transport a b u k w c m] at q
      rw [g];exact q

theorem shift_length (t : Nat) (x : Board) (h : x≠[]) :
    length (shift t x)=length x+2*t := by
  rw [formula,formula,prediction,prediction]
  unfold lo hi
  rw [level_shift false _ _ h,level_shift true _ _ h]
  omega

end Nested
