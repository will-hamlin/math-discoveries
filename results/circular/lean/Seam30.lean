import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 3,0 as Seam30

theorem Seam30.base : Seam30.book.get 0 = Circular.first Cylinder 3 0 := rfl
