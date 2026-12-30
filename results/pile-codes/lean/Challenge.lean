import Fibre
import Book

/-! The twelve-pile puzzle and its two sets of winning openings. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def board : List Nat := [40,20,10,1,1,1,1,1,1,1,1,1]
theorem deck : board=build 9 3 := by decide

theorem towers : Towers 3 board := by
  simp [Towers,board]

theorem puzzle_count :
    winCount board 7=1 ∧ winCount board 8=9 ∧
    winCount board 39=126 ∧ loses board 79 := by
  rw [deck, pascal 9 3 7 (by decide),pascal 9 3 8 (by decide),
    pascal 9 3 39 (by decide)]
  exact ⟨rfl,rfl,by decide,last 9 3 79 (by decide)⟩

theorem seven :
    Wins board 7 y a ↔ y=[40,20,9,0,0,0,0,0,0,0,0,0] ∧ a=7 := by
  rw [shot towers (by decide) (by decide)]
  rfl

theorem eight :
    Wins board 8 y a ↔ ∃ t, Pick (singles 9) t ∧ t.sum=1 ∧ y=39::20::9::t ∧ a=8 := by
  have e : g board=79 := by rw [deck,(size 9 3).2]; decide
  have v : odds (singles 9)=(singles 9).sum := by decide
  have good {t : List Nat} (l : Pick (singles 9) t) (d : t.sum=1) :
      Step board (39::20::9::t) ∧ g (39::20::9::t)=8 := by
    have u : Step (10::singles 9) (9::t) := by
      rcases l with rfl|p
      · exact .head
      · exact .both p
    have f : Same t [1] := .bits (bits_pick v l) rfl d
    have h := same_value (Same.keep (n:=39) (Same.keep (n:=20) (Same.keep (n:=9) f)))
    exact ⟨.both (.tail u),h.trans eight_label⟩
  unfold Wins; rw [balance]
  constructor
  · rintro ⟨(⟨p,rfl⟩|⟨rfl,r⟩),h⟩
    · have l : Pick (singles 9) (y.drop 3) := pick_drop (Or.inr p) 3
      have u := depth (relax_pick towers (.inr p))
      rw [h,bits_full (bits_pick v l)] at u
      have f : (y.drop 3).sum=1 := u.symm
      obtain ⟨t,w⟩ := good l f
      exact ⟨_,l,f,same_bottom towers (.inr p) (.inr t) (h.trans w.symm) rfl,rfl⟩
    · omega
  · rintro ⟨t,l,d,rfl,rfl⟩
    obtain ⟨p,w⟩ := good l d
    exact ⟨.inl ⟨p,rfl⟩,w⟩

end
end PileCodes
