import Covers

/-! Sharpness family. The r piles on the left form one circuit. Each
of them also forms a circuit with its private pile and a common hub. -/
namespace SetNim.Sharp

variable {r n : Nat}

def unit (i : Fin n) : V n := fun j => if i=j then 1 else 0

theorem weight (i : Fin n) : mass (unit i) = 1 := by
  have aux (l : List (Fin n)) (h : l.Nodup) :
      (l.map (unit i)).sum = if i ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.sum_cons,ih b]
      by_cases e : i=j
      · subst j; simp [unit,a]
      · simp [unit,e]
  simpa [mass] using aux _ (List.nodup_finRange n)

theorem constant (n a : Nat) : mass (fun _ : Fin n => a) = n*a := by
  simp only [mass,List.map_const',List.sum_replicate_nat,List.length_finRange]

theorem weigh {k : Nat} (x : V (n+k)) :
    mass x = mass (fun i : Fin n => x ⟨i.val,by omega⟩) +
      mass (fun i : Fin k => x ⟨n+i.val,by omega⟩) := by
  induction k with
  | zero =>
    have z : mass (fun i : Fin 0 => x ⟨n+i.val,by omega⟩) = 0 := rfl
    rw [z]
    rfl
  | succ k ih =>
    have aux {m : Nat} (v : V (m+1)) :
        mass v = mass (fun i : Fin m => v i.castSucc) + v (Fin.last m) := by
      simp [mass,List.finRange_succ_last,List.map_append,List.sum_append,Function.comp_def]
    rw [aux x,aux (m:=k),← Nat.add_assoc]
    have z := ih (fun i : Fin (n+k) => x i.castSucc)
    exact congrArg (fun a => a+x (Fin.last (n+k))) z

abbrev Size (r : Nat) := r+(r+1)
abbrev Row (r : Nat) := V (Size r)

def left (i : Fin r) : Fin (Size r) := ⟨i.val,by unfold Size; omega⟩
def right (i : Fin r) : Fin (Size r) := ⟨r+i.val,by unfold Size; omega⟩
def hub (r : Nat) : Fin (Size r) := ⟨r+r,by unfold Size; omega⟩

theorem slots (i : Fin (Size r)) :
    (∃ j, i=left j) ∨ (∃ j, i=right j) ∨ i=hub r := by
  have := i.isLt
  unfold Size at this
  by_cases a : i.val<r
  · exact .inl ⟨⟨i.val,a⟩,rfl⟩
  by_cases b : i.val<r+r
  · exact .inr (.inl ⟨⟨i.val-r,by omega⟩,Fin.ext (by simp [right]; omega)⟩)
  · exact .inr (.inr (Fin.ext (by simp [hub]; omega)))

def pack (a : Nat) (b : V r) : Row r := fun i =>
  if t : i.val<r then a+b ⟨i.val,t⟩
  else if u : i.val<r+r then b ⟨i.val-r,by omega⟩
  else mass b

@[simp] theorem atL (a : Nat) (b : V r) (i) : pack a b (left i) = a+b i := by
  simp [pack,left]
@[simp] theorem atR (a : Nat) (b : V r) (i) : pack a b (right i) = b i := by
  simp [pack,right]
  intro t; omega
@[simp] theorem atH (a : Nat) (b : V r) : pack a b (hub r) = mass b := by
  simp [pack,hub]
  intro t; omega

@[simp] theorem empty (n : Nat) : mass (0 : V n) = 0 := by
  exact (constant n 0).trans (Nat.mul_zero _)

theorem total (a : Nat) (b : V r) : mass (pack a b) = r*a + 3*mass b := by
  have s := weigh (n:=r) (k:=r+1) (pack a b)
  change mass (pack a b) = mass (fun i => pack a b (left i)) +
      mass (fun i : Fin (r+1) => pack a b ⟨r+i.val,by unfold Size; omega⟩) at s
  rw [weigh (n:=r) (k:=1) (fun i : Fin (r+1) => pack a b ⟨r+i.val,by unfold Size; omega⟩)] at s
  have e : (fun i : Fin 1 => pack a b ⟨r+(r+i.val),by unfold Size; omega⟩) =
      (fun _ : Fin 1 => mass b) := by
    funext i
    have z : i.val=0 := by omega
    have eq : (⟨r+(r+i.val),by unfold Size; omega⟩ : Fin (Size r)) = hub r :=
      Fin.ext (by simp [hub])
    rw [eq,atH]
  rw [e,constant] at s
  change mass (pack a b) = mass (fun i => pack a b (left i)) +
      (mass (fun i => pack a b (right i)) + 1*mass b) at s
  simp only [atL,atR] at s
  have t := mass_add (fun _ : Fin r => a) b
  rw [constant] at t
  change mass (fun i => a + b i) = _ at t
  rw [t] at s
  change mass (pack a b) = r*a + mass b + (mass b + 1*mass b) at s
  omega

theorem pack_sum (a c : Nat) (b d : V r) :
    pack a b + pack c d = pack (a+c) (b+d) := by
  funext i
  rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp [mass_add] <;> omega

abbrev rim (r : Nat) : Row r := pack 1 0
abbrev spoke (j : Fin r) : Row r := pack 0 (unit j)

def Listed (x : Row r) : Prop := x = rim r ∨ ∃ i : Fin r, x = spoke i

theorem bit {x : Row r} (h : Listed x) : Binary x := by
  intro i
  rcases h with rfl|⟨j,rfl⟩ <;>
    rcases slots i with ⟨k,rfl⟩|⟨k,rfl⟩|rfl <;> simp [rim,spoke,weight] <;>
    unfold unit <;> split <;> omega

theorem size {x : Row r} (h : Listed x) : mass x = r ∨ mass x = 3 := by
  rcases h with rfl|⟨j,rfl⟩ <;> simp [rim,spoke,total,weight]

def star (r : Nat) (hr : 3≤r) : Game (Size r) where
  face x := ∀ f, Listed f → ¬ f ≤ x
  empty := by
    intro f h l
    have s := size h
    rw [le_zero l,empty] at s
    omega
  down := by
    intro x y h sub f t l
    apply h f t
    intro i
    have := l i
    have := bit t i
    have := sub i
    omega

variable {hr : 3 ≤ r}

theorem classified {x : Row r} : Circuit (star r hr) x ↔ Listed x := by
  constructor
  · intro h
    have a : ∃ z, Listed z ∧ z≤x := Classical.byContradiction
      fun k => h.1 fun z t b => k ⟨z,t,b⟩
    obtain ⟨z,t,b⟩ := a
    have e := h.2 z b (fun v => v z t (le_refl z))
    exact e ▸ t
  · intro h
    refine ⟨fun v => v x h (le_refl x),?_⟩
    intro y l hy
    have a : ∃ z, Listed z ∧ z≤y := Classical.byContradiction
      fun k => hy fun z t b => k ⟨z,t,b⟩
    obtain ⟨z,t,b⟩ := a
    have u := trans b l
    by_cases q : z=x
    · subst z
      exact funext fun i => Nat.le_antisymm (l i) (b i)
    have diff := smaller u q
    have s := size t
    have m := size h
    rcases h with rfl|⟨i,rfl⟩
    · rcases t with rfl|⟨j,rfl⟩
      · exact False.elim (q rfl)
      · have := u (hub r)
        simp [spoke,rim,weight] at this
    · simp [spoke,total,weight] at diff
      omega

theorem rank (hr : 3≤r) : RankLE (star r hr) r := by
  intro f t
  have := size (classified.mp t)
  omega

theorem coordinates {x : Row r} (hx : Made (star r hr) x) :
    ∃ a b, x=pack a b := by
  induction hx with
  | nil =>
    refine ⟨0,0,?_⟩
    funext i
    rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp
  | cons hf _ ih =>
    obtain ⟨c,d,rfl⟩ := ih
    rcases classified.mp hf with rfl|⟨j,rfl⟩
    · exact ⟨_,_,pack_sum 1 c 0 d⟩
    · exact ⟨_,_,pack_sum 0 c (unit j) d⟩

theorem small (hr : 3≤r) : SafeBox (star r hr) (r-1) := by
  intro x y box hx hy m
  obtain ⟨a,b,rfl⟩ := coordinates hx
  obtain ⟨c,d,rfl⟩ := coordinates hy
  obtain ⟨v,ne,legal,e⟩ := m
  have L (i) : a+b i = c+d i+v (left i) := by simpa using congrFun e (left i)
  have R (i) : b i = d i+v (right i) := by simpa using congrFun e (right i)
  have H : mass b = mass d + v (hub r) := by simpa using congrFun e (hub r)
  have le : d ≤ b := fun i => by have := R i; omega
  by_cases high : c<a
  · apply legal (rim r) (.inl rfl)
    intro i
    rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp [rim]
    have := L j
    have := R j
    omega
  by_cases low : a<c
  · have u : (1 : V r) ≤ b := fun i => by
      have := L i
      rw [one]
      omega
    have h : r ≤ mass b := by
      have l : mass (1 : V r) = r := (constant r 1).trans (Nat.mul_one _)
      by_cases w : (1 : V r)=b
      · rw [← w,l]; omega
      have := smaller u w
      omega
    have := box (hub r)
    rw [atH] at this
    omega
  have same : a=c := by omega
  subst c
  have dif : d ≠ b := by
    intro eq
    subst d
    have s := congrArg mass e
    rw [mass_add] at s
    have := pos ne
    omega
  have more := smaller le dif
  have exists_i : ∃ i, d i < b i := Classical.byContradiction fun bad =>
    dif (funext fun i => Nat.le_antisymm (le i)
      (Nat.le_of_not_gt fun h => bad ⟨i,h⟩))
  obtain ⟨j,m⟩ := exists_i
  apply legal (spoke j) (.inr ⟨j,rfl⟩)
  intro i
  rcases slots i with ⟨k,rfl⟩|⟨k,rfl⟩|rfl
  · simp [spoke,unit]
    split
    · next z => subst k; have := L j; omega
    · omega
  · simp [spoke,unit]
    split
    · next z => subst k; have := R j; omega
    · omega
  · simp [spoke,weight]; omega

theorem build (hr : 3≤r) (b : V r) : Made (star r hr) (pack 0 b) := by
  induction eq : mass b using Nat.strongRecOn generalizing b with
  | ind m ih =>
    by_cases e : b=0
    · subst b
      have u : pack 0 (0 : V r) = 0 := by
        funext i
        rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp
      rw [u]
      exact .nil
    have p : ∃ i, b i ≠ 0 := Classical.byContradiction fun bad =>
      e (funext fun i => Classical.byContradiction fun k => bad ⟨i,k⟩)
    obtain ⟨i,v⟩ := p
    have u : unit i ≤ b := by
      intro j
      unfold unit
      split
      · next k => subst j; omega
      · omega
    have sm := mass_add (unit i) (b-unit i)
    rw [rest u,weight] at sm
    have prev := ih (mass (b-unit i)) (by omega) _ rfl
    have z : Circuit (star r hr) (spoke i) := classified.mpr (.inr ⟨i,rfl⟩)
    have f := SumOf.cons z prev
    unfold spoke at f
    rw [pack_sum,rest u] at f
    exact f

theorem failure (hr : 3≤r) : ¬ SafeBox (star r hr) r := by
  intro h
  have m : mass (1 : V r) = r := (constant r 1).trans (Nat.mul_one _)
  have u : Box r (pack 0 (1 : V r)) := by
    intro i
    rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp [m] <;> omega
  have t : Circuit (star r hr) (rim r) := classified.mpr (.inl rfl)
  apply h u (build hr 1) (.single t)
  let d := pack 0 (1 : V r) - rim r
  have l : rim r ≤ pack 0 (1 : V r) := by
    intro i
    rcases slots i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> simp [rim]
  have blank (i) : d (left i) = 0 := by simp [d,rim]
  refine ⟨d,?_,?_,(rest l).symm⟩
  · intro e
    have v := congrFun e (hub r)
    simp [d,rim,m] at v
    omega
  · intro f k le
    rcases k with rfl|⟨j,rfl⟩
    · have := le (left ⟨0,by omega⟩)
      simp [rim,blank] at this
    · have := le (left j)
      simp [spoke,blank,unit] at this

theorem sharp (r : Nat) (hr : 3≤r) :
    ∃ g : Game (r+(r+1)), RankLE g r ∧ SafeBox g (r-1) ∧ ¬ Generated g :=
  ⟨star r hr, rank hr, small hr, fun h => failure hr ((bounded_moves (rank hr)).mp h)⟩

end SetNim.Sharp
