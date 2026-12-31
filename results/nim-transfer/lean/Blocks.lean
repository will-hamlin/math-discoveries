import Four

/-! Compressed data at a positive aligned block boundary. For each
end j and offset t < j, only the first auxiliary level that has already
used C+t matters. Older blocks need never be stored. -/
namespace Auxiliary
variable {i j b a k c M C D B t u : Nat}

def Past (C i j t : Nat) : Prop :=
  ∃ h z, h ≤ i ∧ z < C ∧ G h j z = C+t

theorem Past.up (p : Past C i j t) (h : i≤a) : Past C a j t := by
  obtain ⟨u,z,e,l,v⟩ := p
  exact ⟨u,z,by omega,l,v⟩

theorem no_past_zero (pow : M=2^k) (align : M∣C) (small : j<M) :
    ¬ Past C 0 j t := by
  rintro ⟨u,z,e,l,v⟩
  rw [Nat.eq_zero_of_le_zero e,plain] at v
  have := (block pow align small).mpr l
  omega

theorem known_past (pow : M=2^k) (align : M∣C) (pos : 0<C)
    (small : j<M) (high : j≤t) : Past C i j t ↔ t<i+j := by
  constructor
  · rintro ⟨h,z,e,l,v⟩
    have := top h j z
    omega
  · intro h
    let u := t+1-j
    have up : 1≤u := by unfold u; omega
    have p := near pow align small (by omega : C≤C-1+u) (by omega)
    exact ⟨u,C-1,by unfold u; omega,by omega,by unfold u at *; omega⟩

def Match (C D B : Nat) : Prop :=
  ∀ j, j≤B → ∀ t, t<j → ∀ i, 0<i → i≤t → i<cost j →
    (Past C i j t ↔ Past D i j t)

theorem Match.rev (h : Match C D B) : Match D C B :=
  fun j s t w i u v z => (h j s t w i u v z).symm

theorem past_iff (pow : M=2^k) (ac : M∣C) (ad : M∣D) (pc : 0<C) (pd : 0<D)
    (big : B<M) (eq : Match C D B) (small : j≤B) (lt : i<cost j) (l : i≤t) :
    Past C i j t ↔ Past D i j t := by
  by_cases z : i=0
  · subst i
    exact iff_of_false (no_past_zero pow ac (by omega)) (no_past_zero pow ad (by omega))
  by_cases u : t<j
  · exact eq j small t u i (by omega) l lt
  exact (known_past pow ac pc (by omega) (by omega)).trans
    (known_past pow ad pd (by omega) (by omega)).symm

theorem send_option (pow : M=2^k) (ac : M∣C) (ad : M∣D) (pc : 0<C) (pd : 0<D)
    (big : B<M) (eq : Match C D B) (small : j≤B) (lt : i<cost j) (l : i≤t)
    (earlier : ∀ h y z, y≤B → h+y+z<i+j+c →
        G h y (C+z)+D=G h y (D+z)+C)
    (m : Has i j (C+c) (C+t)) : Has i j (D+c) (D+t) := by
  obtain ⟨h,y,x,q,v⟩ := m
  unfold Move at q
  by_cases before : x<C
  · have same : y=j := by omega
    subst y
    have p : Past C i j t := ⟨h,x,by omega,before,v⟩
    obtain ⟨u,z,r,s,e⟩ := (past_iff pow ac ad pc pd big eq small lt l).mp p
    exact ⟨u,j,z,by unfold Move; omega,e⟩
  · let z := x-C
    have e : x=C+z := by unfold z; omega
    have p := earlier h y z (by omega) (by omega)
    rw [← e] at p
    exact ⟨h,y,D+z,by unfold Move; omega,by omega⟩

/-- Matching boundary data suffice for *all* subsequent columns and
*all* auxiliary sizes, including the rows omitted from storage. -/
theorem transport (pow : M=2^k) (ac : M∣C) (ad : M∣D) (pc : 0<C) (pd : 0<D)
    (big : B<M) (eq : Match C D B) (small : j≤B) (i c : Nat) :
    G i j (C+c)+D=G i j (D+c)+C := by
  induction h : i+j+c using Nat.strongRecOn generalizing i j c with
  | ind m ih =>
    by_cases q : i<cost j
    · have old (a b z) (t : b≤B) (s : a+b+z<i+j+c) :
          G a b (C+z)+D=G a b (D+z)+C := ih _ (by omega) t a z rfl
      have cl := stays pow ac (by omega : j<M) (by omega : C≤C+c)
      have dl := stays pow ad (by omega : j<M) (by omega : D≤D+c)
      have ca := base i j (C+c)
      have da := base i j (D+c)
      by_cases p : G i j (C+c)+D<G i j (D+c)+C
      · let t := G i j (C+c)-C
        have e : C+t=G i j (C+c) := by unfold t; omega
        have a : Has i j (D+c) (D+t) := hit (by omega)
        have b := send_option pow ad ac pd pc big eq.rev small q
          (by omega : i≤t) (fun a b z u v => (old a b z u v).symm) a
        rw [e] at b
        exact False.elim ((spec _ _ _).1.1 b)
      by_cases p' : G i j (D+c)+C<G i j (C+c)+D
      · let t := G i j (D+c)-D
        have e : D+t=G i j (D+c) := by unfold t; omega
        have a : Has i j (C+c) (C+t) := hit (by omega)
        have b := send_option pow ac ad pc pd big eq small q (by omega : i≤t) old a
        rw [e] at b
        exact False.elim ((spec _ _ _).1.1 b)
      omega
    · have u : cost j ≤ i := by omega
      rw [cap u,cap u]
      omega

abbrev Slot := Nat × Nat

def slotsUpTo (B : Nat) : List Slot :=
  (List.range (B+1)).flatMap fun j => (List.range j).map fun t => (j,t)

theorem valid (h : j≤B) (e : t<j) : (j,t) ∈ slotsUpTo B :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨t,List.mem_range.mpr e,rfl⟩⟩

def ceiling (s : Slot) := min s.2 (cost s.1 - 1)

/-- Count the initial absent entries in a monotone column of queries.
The value equal to the ceiling is the sentinel for "none seen". -/
noncomputable def label (C : Nat) (s : Slot) : Nat :=
  mex fun r => r < ceiling s ∧ ¬ Past C (r+1) s.1 s.2

theorem label_spec (C : Nat) (s : Slot) :
    Mex (fun r => r < ceiling s ∧ ¬ Past C (r+1) s.1 s.2) (label C s) :=
  mex_spec (u:=ceiling s) (fun p => Nat.lt_irrefl _ p.1)

theorem label_le (C : Nat) (s : Slot) : label C s ≤ ceiling s :=
  Nat.le_of_not_gt fun e => Nat.lt_irrefl _ ((label_spec C s).2 _ e).1

theorem decode (C j t : Nat) (p : 0<i) (l : i≤t) (u : i<cost j) :
    Past C i j t ↔ label C (j,t)<i := by
  have a := label_spec C (j,t)
  constructor
  · intro h
    by_cases q : label C (j,t)<i
    · exact q
    have b := (a.2 (i-1) (by omega)).2
    rw [Nat.sub_add_cancel p] at b
    exact False.elim (b h)
  · intro h
    have b : label C (j,t) < ceiling (j,t) := by simp [ceiling]; omega
    have s : Past C (label C (j,t)+1) j t := Classical.byContradiction fun no => a.1 ⟨b,no⟩
    exact s.up h

noncomputable def signature (C B : Nat) := (slotsUpTo B).map (label C)

theorem same_labels (e : signature C B = signature D B) : Match C D B := by
  intro j h t l i p q u
  rw [decode C j t p q u,decode D j t p q u]
  rw [List.map_eq_map_iff.mp e _ (valid h l)]

def words : List Slot → List (List Nat)
  | [] => [[]]
  | s::l => (List.range (ceiling s+1)).flatMap fun v => (words l).map (v :: ·)

theorem listed (C : Nat) (l : List Slot) : l.map (label C) ∈ words l := by
  induction l with
  | nil => simp [words]
  | cons s l ih =>
    rw [words,List.map_cons]
    apply List.mem_flatMap.mpr
    exact ⟨label C s,List.mem_range.mpr (Nat.lt_succ_of_le (label_le C s)),
      List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem word_count (l : List Slot) :
    (words l).length = (l.map (fun s => ceiling s+1)).prod := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [words,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,List.length_range,ih,List.map_cons,List.prod_cons]

def count (B : Nat) := ((slotsUpTo B).map (fun s => ceiling s+1)).prod

theorem collide (B M : Nat) :
    ∃ x y, x<y ∧ y≤count B ∧ Match ((x+1)*M) ((y+1)*M) B := by
  let f (i : Fin (count B+1)) := signature ((i.val+1)*M) B
  apply Classical.byContradiction
  intro bad
  have inj {i j : Fin (count B+1)} (e : f i=f j) : i=j := by
    have u := i.isLt
    have v := j.isLt
    by_cases p : i.val<j.val
    · exact False.elim (bad ⟨i.val,j.val,p,by omega,same_labels e⟩)
    by_cases q : j.val<i.val
    · exact False.elim (bad ⟨j.val,i.val,q,by omega,same_labels e.symm⟩)
    exact Fin.ext (by omega)
  have nd : ((List.finRange (count B+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    exact fun {_ _} ne e => ne (inj e)
  have sub : (List.finRange (count B+1)).map f ⊆ words (slotsUpTo B) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact listed _ _
  have r := nd.length_le_of_subset sub
  rw [List.length_map,List.length_finRange,word_count] at r
  exact Nat.not_succ_le_self _ r

/-- Common onset and additive period for the full family, with
the product bound. The middle pile is unbounded. -/
theorem common (pow : M=2^k) (big : B<M) :
    ∃ C p, 0<C ∧ 0<p ∧ C+p≤(count B+1)*M ∧ M∣C ∧ M∣p ∧
      ∀ i j, j≤B → ∀ u q, G i j (C+u+q*p)=G i j (C+u)+q*p := by
  obtain ⟨x,y,h,l,e⟩ := collide B M
  let C := (x+1)*M
  let D := (y+1)*M
  let p := D-C
  have pos : 0<M := by omega
  have cp : 0<C := Nat.mul_pos (by omega) pos
  have lt : C<D := Nat.mul_lt_mul_of_pos_right (by omega) pos
  have dp : 0<D := by omega
  have ac : M∣C := Nat.dvd_mul_left M _
  have ad : M∣D := Nat.dvd_mul_left M _
  have bound : D≤(count B+1)*M := Nat.mul_le_mul_right M (by omega)
  have eq : D=C+p := by unfold p; omega
  refine ⟨C,p,cp,by omega,by omega,ac,Nat.dvd_sub ad ac,?_⟩
  intro i j hj u q
  induction q with
  | zero => simp
  | succ q ih =>
    have z := transport pow ac ad cp dp big e hj i (u+q*p)
    rw [Nat.succ_mul]
    rw [show C+u+(q*p+p)=D+(u+q*p) by omega]
    rw [show C+(u+q*p)=C+u+q*p by omega,ih] at z
    omega

/-- Past one boundary the losing set is a union of diagonal rays
in the last two coordinates. The period works simultaneously for
every middle-pile size and each first pile up to the chosen bound. -/
theorem rays (pow : M=2^k) (big : B<M) :
    ∃ C p, 0<C ∧ 0<p ∧ C+p≤(count B+1)*M ∧
      ∀ j, j≤B → ∀ i u q d, Loss j i (C+u+q*p) d ↔ d=G i j (C+u)+q*p := by
  obtain ⟨C,p,a,b,c,_,_,e⟩ := common pow big
  refine ⟨C,p,a,b,c,?_⟩
  intro j hj i u q d
  rw [criterion,e i j hj u q,eq_comm]

end Auxiliary
