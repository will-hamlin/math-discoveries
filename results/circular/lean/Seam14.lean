import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 1,4 as Seam14

theorem Seam14.base : Seam14.book.get 0 = Circular.first Cylinder 1 4 := rfl
