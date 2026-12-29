import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 6,0 as Seam60

theorem Seam60.base : Seam60.book.get 0 = Circular.first Cylinder 6 0 := rfl
