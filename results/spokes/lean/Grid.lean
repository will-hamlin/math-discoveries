import StarShift

/-! Independent finite rectangles for a short tail or a witness. -/
namespace Spokes.Star
open StarKayles
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def Grid (g : Row) (S N : Nat) : Prop :=
  ∀ s : Fin S, g s.val 0=s.val ∧ run g s.val 1 N=true

instance (g : Row) (S N : Nat) : Decidable (Grid g S N) := by
  unfold Grid
  infer_instance

theorem rectangle {f g : Row} {s n : Nat}
    (same : ∀ i, i≤s → ∀ j, j≤n → i+j<s+n → f i j=g i j) :
    accepts f s n=accepts g s n := by
  have one {f g : Row} (a : ∀ i, i≤s → ∀ j, j≤n → i+j<s+n → f i j=g i j)
      (z) (h : accepts f s n z) : accepts g s n z := by
    rcases h with ⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩
    · exact .inl ⟨r,h,(a _ (by omega) _ (by omega) (by omega)).symm.trans e⟩
    · rw [a r h 0 (by omega) (by omega),a 0 (by omega) j (by omega) (by omega)] at e
      exact .inr (.inl ⟨r,j,h,t,e⟩)
    · rw [a s (by omega) i (by omega) (by omega),a 0 (by omega) j (by omega) (by omega)] at e
      exact .inr (.inr ⟨i,j,d,h,t,e⟩)
  exact funext (fun z => propext ⟨one same z,one (fun i h j t u => (same i h j t u).symm) z⟩)

theorem grid_ok {g : Row} {S N s n : Nat} (ok : Grid g S N) (hs : s<S) (hn : n≤N) :
    grundy s n=g s n := by
  induction len : s+n using Nat.strongRecOn generalizing s n with
  | ind m ih =>
    obtain ⟨a,b⟩ := ok ⟨s,hs⟩
    by_cases e : n=0
    · subst n; exact (grundy_center s).trans a.symm
    have u := mex s n
    have t : accepts grundy s n=accepts g s n :=
      rectangle (fun i hi j hj h => ih _ (by omega) (by omega : i<S) (by omega : j≤N) rfl)
    rw [t] at u
    exact unique_mex u (passed (by omega) (run_ok b n (by omega) (by omega)))

def mask (g : Row) (a n : Nat) := marks (fun i => g i n) (16*a) >>> (16*a)

def GridRepeat (g : Row) (a p N : Nat) : Prop :=
  ∀ n : Fin (N+1), mask g a n.val=mask g (a+p) n.val

instance (g : Row) (a p N : Nat) : Decidable (GridRepeat g a p N) := by
  unfold GridRepeat; infer_instance

theorem present {g : Row} {S N a n : Nat} (ok : Grid g S N) (hs : 16*a≤S)
    (hn : n≤N) (r : Nat) :
    (mask g a n).testBit r=true ↔ Past a n (16*a+r) := by
  rw [mask,Nat.testBit_shiftRight,member]
  constructor
  · rintro ⟨i,l,u⟩
    exact ⟨i,l,by rw [grid_ok ok (by omega) hn]; omega⟩
  · rintro ⟨i,l,u⟩
    rw [grid_ok ok (by omega) hn] at u
    exact ⟨i,l,by omega⟩

theorem cache_ok {g : Row} {S a p N : Nat} (ok : Grid g S N)
    (hs : 16*(a+p)≤S) (rep : GridRepeat g a p N) : Cache N a p := by
  intro n hn z hz
  have q : mask g a n=mask g (a+p) n := rep ⟨n,by omega⟩
  have u := present ok (by omega : 16*a≤S) hn (z-16*a)
  rw [q,present ok hs hn,show 16*a+(z-16*a)=z by omega,
    show 16*(a+p)+(z-16*a)=z+16*p by omega] at u
  exact u.symm

def sample (s n : Nat) : Nat :=
  let data := match s with
    | 0 => 0x62010871052020441c61010831011c20441821010831010c2040
    | 1 => 0x71880421c41480811071840420c40470811060840420c4043081
    | 2 => 0x409000e30710b0c204e2480011cc1480c20401880010861440c2
    | 3 => 0xf28620004c245283080286200283185283201146200147185103
    | 4 => 0x21054030011c620028234518d2002862002c82451892051c6144
    | 5 => 0xe40424b08030f4080033cc10b40930f3882432cc14b1c9207185
    | 6 => 0x24b30940348944a30840b30918a24c40a14928b10c18a2481c6
    | 7 => 0x116122cc34229031338c5133d030f2c930e28c40a2cd24b289207
    | 8 => 0x148944f48640a24c4124c944f49140a24c38a20928e34c2ca248
    | _ => 0
  (data >>> (6*n)) &&& 63

theorem witness : grundy 8 34=1 := by
  have h : Grid sample 9 34 := by decide +kernel
  rw [grid_ok h (by decide) (by decide)]
  decide +kernel

end Spokes.Star
