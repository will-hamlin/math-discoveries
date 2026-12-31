import Cap

/-! A greedy choice process that adds one mark per step. Whenever two
passes choose different places, the smaller choice is already marked
on the other pass. One pass discards P bits and leaves s bits. -/
namespace Many

theorem collision (f : Nat → Nat) {s : Nat} (b : ∀ i, i ≤ s → f i < s) :
    ∃ i j, i<j ∧ j≤s ∧ f i=f j := by
  apply Classical.byContradiction
  intro bad
  let u i := if i ≤ s then f i else i
  have ord {i j} (h : i<j) : u i ≠ u j := by
    unfold u
    split <;> split
    · exact fun e => bad ⟨i,j,h,by omega,e⟩
    · have := b i (by omega)
      omega
    · omega
    · omega
  have inj : ∀ i j, u i=u j → i=j := by
    intro i j e
    have l : ¬ i<j := fun p => ord p e
    have r : ¬ j<i := fun p => ord p e.symm
    omega
  have := Auxiliary.slots (a:=s) (c:=0) (T:=s) u inj
    (fun i h => ⟨Nat.zero_le _,by simp only [u,if_pos h]; exact b _ h⟩)
  omega

open scoped Classical

noncomputable def mask (b : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => 2*mask b n + if b n then 1 else 0

theorem mask_lt (b : Nat → Prop) (s : Nat) : mask b s < 2^s := by
  induction s with
  | zero => simp [mask]
  | succ s ih =>
    rw [mask,Nat.pow_succ]
    split <;> omega

theorem decode {b c : Nat → Prop} {s : Nat} (h : mask b s=mask c s) :
    ∀ z, z<s → (b z ↔ c z) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [mask,mask] at h
    intro z l
    by_cases e : z=s
    · subst z
      split at h <;> split at h <;> first | omega | simp_all
    · apply ih _ z (by omega)
      split at h <;> split at h <;> omega

noncomputable def num (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => num f n + if f n then 1 else 0

theorem num_mono {f g : Nat → Prop} {s : Nat} (p : ∀ z, z<s → f z → g z) :
    num f s ≤ num g s := by
  induction s with
  | zero => simp [num]
  | succ s ih =>
    have h := ih (fun z l => p z (by omega))
    have := p s (by omega)
    rw [num,num]
    split <;> split <;> first | omega | contradiction | solve | grind

theorem num_eq {f g : Nat → Prop} {s : Nat} (p : ∀ z, z<s → (f z ↔ g z)) :
    num f s = num g s :=
  Nat.le_antisymm (num_mono fun z h => (p z h).mp) (num_mono fun z h => (p z h).mpr)

theorem insert_mark {f : Nat → Prop} {s x : Nat} (l : x<s) (p : ¬ f x) :
    num (fun z => f z ∨ x=z) s = num f s+1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [num]
    by_cases e : x=s
    · subst x
      have t := num_eq (f:=fun z => f z ∨ s=z) (g:=f) (s:=s) (by
        intro z h
        exact or_iff_left (by omega))
      simp [t,p]
    · rw [ih (by omega)]
      simp [e,Nat.add_right_comm]

theorem discard (f : Nat → Prop) (p s : Nat) :
    num f (p+s) ≤ p + num (fun z => f (p+z)) s := by
  induction s with
  | zero =>
    simp [num]
    induction p with
    | zero => simp [num]
    | succ p ih => rw [num]; split <;> omega
  | succ s ih =>
    rw [← Nat.add_assoc]
    simp only [num]
    omega

structure Bank (s P : Nat) where
  h : Nat → Nat → Nat → Prop
  pick : Nat → Nat → Nat
  top : ∀ n t z, h n t z → z<s+t
  lo : ∀ n t, pick n t ≤ s+t
  newMark : ∀ n t, ¬ h n t (pick n t)
  add : ∀ n t z, h n (t+1) z ↔ h n t z ∨ pick n t=z
  early : ∀ n m t, pick n t < pick m t → h m t (pick n t)
  slide : ∀ n z, h (n+1) 0 z ↔ h n P (P+z)

namespace Bank
variable {s P : Nat} (b : Bank s P) {n m t z : Nat}

def Same (n m : Nat) := ∀ z, b.h n 0 z ↔ b.h m 0 z

theorem follow (e : b.Same n m) (t : Nat) : ∀ z, b.h n t z ↔ b.h m t z := by
  induction t with
  | zero => exact e
  | succ t ih =>
    have l : ¬ b.pick n t < b.pick m t :=
      fun p => b.newMark n t ((ih _).mpr (b.early _ _ _ p))
    have r : ¬ b.pick m t < b.pick n t :=
      fun p => b.newMark m t ((ih _).mp (b.early _ _ _ p))
    intro z
    rw [b.add,b.add,ih,show b.pick n t=b.pick m t by omega]

theorem cycle :
    ∃ k q, k < 2^s ∧ 0 < q ∧ ∀ n, k ≤ n → b.Same n (n+q) := by
  obtain ⟨k,j,l,u,h⟩ := collision (fun n => mask (b.h n 0) s) (fun n _ => mask_lt _ _)
  refine ⟨k,j-k,by omega,by omega,?_⟩
  intro n p
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction r with
  | zero =>
    rw [Nat.add_zero,show k+(j-k)=j by omega]
    intro z
    by_cases hz : z<s
    · exact decode h _ hz
    · exact iff_of_false (fun a => by have := b.top _ _ _ a; omega)
        (fun a => by have := b.top _ _ _ a; omega)
  | succ r ih =>
    intro z
    rw [← Nat.add_assoc,show k+r+1+(j-k)=k+r+(j-k)+1 by omega,b.slide,b.slide]
    exact b.follow ih P _

noncomputable def both (n m t : Nat) :=
  num (fun z => b.h n t z ∧ b.h m t z) (s+t)

theorem comm (n m t : Nat) : b.both n m t = b.both m n t :=
  num_eq fun _ _ => and_comm

theorem grow (n m t : Nat) :
    b.both n m t + 1 ≤ b.both n m (t+1) ∧
    (b.pick n t < b.pick m t → b.h n t (b.pick m t) →
      b.both n m t + 2 ≤ b.both n m (t+1)) := by
  let old := fun z => b.h n t z ∧ b.h m t z
  let now := fun z => b.h n (t+1) z ∧ b.h m (t+1) z
  let x := min (b.pick n t) (b.pick m t)
  have u := b.lo n t
  have v := b.lo m t
  have newx : ¬ old x := by
    rintro ⟨p,q⟩
    unfold x at p q
    by_cases z : b.pick n t ≤ b.pick m t
    · rw [Nat.min_eq_left z] at p
      exact b.newMark n t p
    rw [Nat.min_eq_right (by omega)] at q
    exact b.newMark m t q
  have out : now x := by
    unfold now x
    rw [b.add,b.add]
    rcases Nat.lt_trichotomy (b.pick n t) (b.pick m t) with p|p|p
    · rw [Nat.min_eq_left (by omega)]
      exact ⟨.inr rfl,.inl (b.early n m t p)⟩
    · simp [p]
    · rw [Nat.min_eq_right (by omega)]
      exact ⟨.inl (b.early m n t p),.inr rfl⟩
  have incl (z) (h : old z ∨ x=z) : now z := by
    rcases h with ⟨l,r⟩|rfl
    · exact ⟨(b.add _ _ _).mpr (.inl l),(b.add _ _ _).mpr (.inl r)⟩
    · exact out
  have eq : b.both n m t = num old (s+t+1) := by
    change num old (s+t) = _
    have no : ¬ old (s+t) := fun p => Nat.lt_irrefl _ (b.top n t _ p.1)
    simp [num,no]
  let one := fun z => old z ∨ x=z
  have ad : num one (s+t+1) = b.both n m t + 1 := by
    rw [eq]
    exact insert_mark (by unfold x; omega) newx
  constructor
  · rw [← ad]
    exact num_mono (g:=now) fun z _ => incl z
  · intro lt marked
    have fresh : ¬ one (b.pick m t) := by
      rintro (h|h)
      · exact b.newMark m t h.2
      · unfold x at h
        omega
    have more := insert_mark (s:=s+t+1) (by omega) fresh
    rw [ad] at more
    rw [← more]
    apply num_mono (g:=now)
    intro z _ h
    rcases h with h|rfl
    · exact incl z h
    exact ⟨(b.add _ _ _).mpr (.inl marked),(b.add _ _ _).mpr (.inr rfl)⟩

theorem run (n m t u : Nat) :
    b.both n m t + u ≤ b.both n m (t+u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have := (b.grow n m (t+u)).1
    rw [← Nat.add_assoc t]
    omega

theorem lose (n m : Nat) :
    b.both n m P ≤ P+b.both (n+1) (m+1) 0 := by
  unfold both
  simp only [Nat.add_zero, b.slide]
  rw [Nat.add_comm s P]
  exact discard _ _ _

theorem advance (n m u : Nat) : b.both n m 0 ≤ b.both (n+u) (m+u) 0 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have p := b.run (n+u) (m+u) 0 P
    rw [Nat.zero_add] at p
    have := b.lose (n+u) (m+u)
    rw [← Nat.add_assoc,← Nat.add_assoc m u]
    omega

def Repeats (k q : Nat) := ∀ i, k≤i → b.Same i (i+q)

variable {k q : Nat}

/-- Two different picks cannot both have been marked by the opposite
pass. This would permanently increase the size of the intersection. -/
theorem free (p : b.Repeats k q) (pos : 0<q) (u : k≤n) (v : k≤m) (l : t<P)
    (e : b.pick n t < b.pick m t) : ¬ b.h n t (b.pick m t) := by
  intro h
  have a := b.run n m 0 t
  rw [Nat.zero_add] at a
  have g := (b.grow n m t).2 e h
  have d := b.run n m (t+1) (P-(t+1))
  rw [show t+1+(P-(t+1))=P by omega] at d
  have c := b.lose n m
  have f := b.advance (n+1) (m+1) (q-1)
  rw [show n+1+(q-1)=n+q by omega,show m+1+(q-1)=m+q by omega] at f
  have eq : b.both n m 0 = b.both (n+q) (m+q) 0 :=
    num_eq (fun z _ => and_congr (p n u z) (p m v z))
  omega

theorem picked (p : b.Repeats k q) (pos : 0<q) (u : k≤n) (v : k≤m) (l : t<P) :
    b.h n t (b.pick m t) ↔ b.pick m t < b.pick n t := by
  refine ⟨fun e => ?_,b.early m n t⟩
  rcases Nat.lt_trichotomy (b.pick m t) (b.pick n t) with lt|eq|gt
  · exact lt
  · rw [eq] at e
    exact False.elim (b.newMark n t e)
  · exact False.elim (b.free p pos u v l gt e)

def Signal (k : Nat) (w : Nat → Prop) : Prop :=
  (∀ n m, k≤n → k≤m → (w n ↔ w m)) ∨
  ∃ i, i<s ∧ ∀ n, k≤n → (w n ↔ b.h n 0 i)

theorem Signal.of_equiv {b : Bank s P} {w v : Nat → Prop} (h : b.Signal k w)
    (e : ∀ n, k≤n → (v n ↔ w n)) : b.Signal k v := by
  rcases h with a|⟨i,l,a⟩
  · exact .inl (fun n m u t => (e n u).trans ((a n m u t).trans (e m t).symm))
  · exact .inr ⟨i,l,fun n u => (e n u).trans (a n u)⟩

/-- Every nonconstant signal at the end of a pass is a copy of one of
the input signals. At a place picked on some pass, look at the nearest
smaller place picked on any pass. -/
theorem wires (p : b.Repeats k q) (pos : 0<q) (ht : t≤P) (z : Nat) :
    b.Signal k (fun n => b.h n t z) := by
  induction t generalizing z with
  | zero =>
    by_cases l : z<s
    · exact .inr ⟨z,l,fun _ _ => Iff.rfl⟩
    · exact .inl (fun n m _ _ =>
        iff_of_false (fun h => by have := b.top _ _ _ h; omega)
          (fun h => by have := b.top _ _ _ h; omega))
  | succ t ih =>
    by_cases here : ∃ m, k≤m ∧ b.pick m t=z
    · obtain ⟨m,v,rfl⟩ := here
      have view (n) (u : k≤n) :
          b.h n (t+1) (b.pick m t) ↔ b.pick m t ≤ b.pick n t := by
        rw [b.add,b.picked p pos u v (by omega)]
        omega
      let earlier := fun y => y < b.pick m t ∧ ∃ i, k≤i ∧ b.pick i t=y
      by_cases ex : ∃ y, y ≤ b.pick m t ∧ earlier y
      · obtain ⟨y,_,⟨small,i,w,rfl⟩,maxi⟩ := last_true earlier ex
        have eq : ∀ n, k≤n → (b.h n (t+1) (b.pick m t) ↔ b.h n t (b.pick i t)) := by
          intro n u
          rw [view n u,b.picked p pos u w (by omega)]
          have mid : ¬ (b.pick i t < b.pick n t ∧ b.pick n t < b.pick m t) :=
            fun e => maxi _ e.1 (by omega) ⟨e.2,n,u,rfl⟩
          omega
        exact Signal.of_equiv (ih (by omega) (b.pick i t)) eq
      · have all (n) (u : k≤n) : b.h n (t+1) (b.pick m t) := by
          apply (view n u).mpr
          exact Nat.le_of_not_gt (fun l => ex ⟨_,by omega,l,n,u,rfl⟩)
        exact .inl (fun n m u v => iff_of_true (all n u) (all m v))
    · apply Signal.of_equiv (ih (by omega) z)
      intro n u
      rw [b.add]
      exact or_iff_left (fun e => here ⟨n,u,e⟩)

theorem shifted (p : b.Repeats k q) (pos : 0<q) (l : z<s) (r : Nat) :
    b.Signal k (fun n => b.h (n+r) 0 z) := by
  induction r with
  | zero => exact .inr ⟨z,l,fun _ _ => Iff.rfl⟩
  | succ r ih =>
    rcases ih with c|⟨i,v,e⟩
    · left
      intro n m u w
      change b.h (n+(r+1)) 0 z ↔ b.h (m+(r+1)) 0 z
      rw [show n+(r+1)=n+1+r by omega,show m+(r+1)=m+1+r by omega]
      exact c _ _ (by omega) (by omega)
    · apply Signal.of_equiv (b.wires p pos (Nat.le_refl P) (P+i))
      intro n u
      change b.h (n+(r+1)) 0 z ↔ _
      rw [show n+(r+1)=n+1+r by omega,← b.slide]
      exact e (n+1) (by omega)

theorem times (f : Nat → Prop) {l d : Nat} (e : ∀ n, l≤n → (f n ↔ f (n+d)))
    (m n : Nat) (lo : l≤n) : f n ↔ f (n+m*d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (e _ (by omega))

theorem short_clock (p : b.Repeats k q) (pos : 0<q) (l : z<s) :
    ∃ d, 0<d ∧ d≤s ∧ ∀ n, k≤n → (b.h n 0 z ↔ b.h (n+d) 0 z) := by
  let f := fun n => b.h n 0 z
  have pair : ∃ i j, i<j ∧ j≤s ∧ ∀ n, k≤n → (f (n+i) ↔ f (n+j)) := by
    by_cases same : ∃ i, i<s ∧ ∀ n m, k≤n → k≤m → (f (n+i) ↔ f (m+i))
    · obtain ⟨i,lt,h⟩ := same
      refine ⟨i,i+1,by omega,by omega,?_⟩
      intro n u
      rw [show n+(i+1)=n+1+i by omega]
      exact h _ _ u (by omega)
    have get (i) (le : i ≤ s) :
        ∃ j, j<s ∧ ∀ n, k≤n → (f (n+i) ↔ b.h n 0 j) := by
      rcases b.shifted p pos l i with c|e
      · by_cases lt : i<s
        · exact False.elim (same ⟨i,lt,c⟩)
        · have h (n) (u : k≤n) : f (n+(s-1)) ↔ f (n+(s-1)+q) :=
            p _ (by omega) z
          apply False.elim
          apply same
          refine ⟨s-1,by omega,?_⟩
          intro n m u v
          refine (h n u).trans (Iff.trans ?_ (h m v).symm)
          rw [show n+(s-1)+q=n+(q-1)+i by omega,
              show m+(s-1)+q=m+(q-1)+i by omega]
          exact c _ _ (by omega) (by omega)
      · exact e
    let g i := if h : i≤s then (get i h).choose else 0
    have spec (i) (h : i≤s) :
        g i<s ∧ ∀ n, k≤n → (f (n+i) ↔ b.h n 0 (g i)) := by
      simp only [g,dif_pos h]
      exact (get i h).choose_spec
    obtain ⟨i,j,e,w,nq⟩ := collision g (s:=s) (fun i h => (spec i h).1)
    refine ⟨i,j,e,w,?_⟩
    intro n u
    rw [(spec i (by omega)).2 n u,(spec j w).2 n u,nq]
  obtain ⟨i,j,lij,js,e⟩ := pair
  refine ⟨j-i,by omega,by omega,?_⟩
  intro n u
  have eq (t) (v : k≤t) : f t ↔ f (t+q) := p t v z
  have big : i≤i*q := Nat.le_mul_of_pos_right i pos
  refine (times f eq i n u).trans (Iff.trans ?_ (times f eq i (n+(j-i)) (by omega)).symm)
  have a := e (n+i*q-i) (by omega)
  rwa [show n+i*q-i+i=n+i*q by omega,show n+i*q-i+j=n+(j-i)+i*q by omega] at a

/-- A common multiple of 1,...,s suffices. The transient is bounded
by the number of binary states. -/
theorem period {L : Nat} (multiple : ∀ d, 0<d → d≤s → d ∣ L)
    (n : Nat) (large : 2^s≤n) : b.Same n (n+L) := by
  obtain ⟨k,q,h,pos,p⟩ := b.cycle
  intro z
  by_cases l : z<s
  · obtain ⟨d,u,v,e⟩ := b.short_clock p pos l
    obtain ⟨m,rfl⟩ := multiple d u v
    rw [Nat.mul_comm d m]
    exact times (fun i => b.h i 0 z) e m n (by omega)
  · exact iff_of_false (fun a => by have := b.top _ _ _ a; omega)
      (fun a => by have := b.top _ _ _ a; omega)

end Bank
end Many
