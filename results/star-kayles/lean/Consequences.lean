import Grundy

namespace StarKayles

theorem as_core (ok : Correct value 7) (k : Nat) :
    Fixed.Recurrence (fun _ _ => True) (fun s c => c≤s) grundy k := by
  have path : ∀ n, grundy 0 n=value 0 n := table_unique ok (by decide : 0≤7)
  intro s hs n hn
  have rule := actual k s n (.inl hs)
  have e : accepts grundy s n =
      Fixed.choices (fun _ _ => True) (fun s c => c≤s) grundy s n := by
    funext z
    apply propext
    simp only [accepts,Fixed.choices,grundy_center,path,true_and]
    apply or_congr_right
    apply or_congr_left
    constructor
    · rintro ⟨r,j,u,t,m⟩
      exact ⟨r,u,by rw [show n-1=j by omega,m]⟩
    · rintro ⟨r,u,t⟩
      exact ⟨r,n-1,u,by omega,t⟩
  rw [e] at rule
  exact rule

theorem fixed_value (ok : Correct value 7) (k v : Nat) :
    ∃ a p, 0<p ∧ p%12=0 ∧
      ∀ n, a≤n → ∀ s, s≤k → (grundy s n=v ↔ grundy s (n+p)=v) := by
  have h : v+8<2^(v+8) := Nat.lt_two_pow_self
  obtain ⟨a,p,u,r,w⟩ := Fixed.truncated (as_core ok k) (by omega : 8<2^(v+8))
  exact ⟨a,p,u,r,fun n hn s hs => w n hn s hs v (by omega)⟩

theorem bounded_iff (ok : Correct value 7) (s : Nat) :
    (∃ b, ∀ n, grundy s n≤b) ↔
    (∃ a p, 0<p ∧ p%12=0 ∧ Repeat grundy s a p) := by
  constructor
  · rintro ⟨b,u⟩
    have h : b+8<2^(b+8) := Nat.lt_two_pow_self
    exact Fixed.bounded (as_core ok s) (Nat.le_refl s)
      (by omega : 8<2^(b+8)) (fun n => by have := u n; omega)
  · rintro ⟨a,p,hp,_,r⟩
    have finite (k : Nat) : ∃ b, ∀ n, n<k → grundy s n≤b := by
      induction k with
      | zero => exact ⟨0,by omega⟩
      | succ k ih =>
        obtain ⟨b,v⟩ := ih
        refine ⟨max b (grundy s k),?_⟩
        intro n hn
        by_cases e : n=k
        · exact e.symm ▸ Nat.le_max_right _ _
        · exact Nat.le_trans (v n (by omega)) (Nat.le_max_left _ _)
    obtain ⟨b,v⟩ := finite (a+p)
    refine ⟨b,?_⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases t : n<a+p
      · exact v n t
      obtain ⟨i,rfl⟩ : ∃ i, n=i+p := ⟨n-p,by omega⟩
      rw [r i (by omega)]
      exact ih _ (by omega)

end StarKayles
