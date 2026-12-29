import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 4,1 as Seam41

theorem Seam41.base : Seam41.book.get 0 = Circular.first Cylinder 4 1 := rfl
