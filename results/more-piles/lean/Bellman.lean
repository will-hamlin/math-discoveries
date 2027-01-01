import Cells
namespace Caps.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

/-! Split the kernel reductions into short, independent batches. -/
private def chunk3_1 := ((rows 3).drop 0).take 12
private theorem ok3_1 : chunk3_1.all (valid 3)=true := by decide +kernel

private def chunk3_2 := ((rows 3).drop 12).take 10
private theorem ok3_2 : chunk3_2.all (valid 3)=true := by decide +kernel

private def chunk3_3 := ((rows 3).drop 22).take 9
private theorem ok3_3 : chunk3_3.all (valid 3)=true := by decide +kernel

private theorem ok3 : (rows 3).all (valid 3)=true := by
  have e : rows 3 = chunk3_1 ++ chunk3_2 ++ chunk3_3 := by decide +kernel
  rw [e]
  simp only [List.all_append,ok3_1,ok3_2,ok3_3,Bool.and_self]

private def chunk4_1 := ((rows 4).drop 0).take 12
private theorem ok4_1 : chunk4_1.all (valid 4)=true := by decide +kernel

private def chunk4_2 := ((rows 4).drop 12).take 10
private theorem ok4_2 : chunk4_2.all (valid 4)=true := by decide +kernel

private def chunk4_3 := ((rows 4).drop 22).take 8
private theorem ok4_3 : chunk4_3.all (valid 4)=true := by decide +kernel

private def chunk4_4 := ((rows 4).drop 30).take 8
private theorem ok4_4 : chunk4_4.all (valid 4)=true := by decide +kernel

private def chunk4_5 := ((rows 4).drop 38).take 8
private theorem ok4_5 : chunk4_5.all (valid 4)=true := by decide +kernel

private def chunk4_6 := ((rows 4).drop 46).take 6
private theorem ok4_6 : chunk4_6.all (valid 4)=true := by decide +kernel

private def chunk4_7 := ((rows 4).drop 52).take 6
private theorem ok4_7 : chunk4_7.all (valid 4)=true := by decide +kernel

private def chunk4_8 := ((rows 4).drop 58).take 6
private theorem ok4_8 : chunk4_8.all (valid 4)=true := by decide +kernel

private def chunk4_9 := ((rows 4).drop 64).take 4
private theorem ok4_9 : chunk4_9.all (valid 4)=true := by decide +kernel

private theorem ok4 : (rows 4).all (valid 4)=true := by
  have e : rows 4 = chunk4_1 ++ chunk4_2 ++ chunk4_3 ++ chunk4_4 ++ chunk4_5 ++ chunk4_6 ++ chunk4_7 ++ chunk4_8 ++ chunk4_9 := by decide +kernel
  rw [e]
  simp only [List.all_append,ok4_1,ok4_2,ok4_3,ok4_4,ok4_5,ok4_6,ok4_7,ok4_8,ok4_9,Bool.and_self]

theorem all_rows (k : Nat) (h : k=3 ∨ k=4) :
    (rows k).all (valid k)=true := by
  rcases h with rfl|rfl
  · exact ok3
  · exact ok4

end Caps.Check
