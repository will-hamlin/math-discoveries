import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 7,0 as Seam70

theorem Seam70.base : Seam70.book.get 0 = Circular.first Cylinder 7 0 := rfl
