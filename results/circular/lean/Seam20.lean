import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 2,0 as Seam20

theorem Seam20.base : Seam20.book.get 0 = Circular.first Cylinder 2 0 := rfl
