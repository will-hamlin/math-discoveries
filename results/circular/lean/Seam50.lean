import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 5,0 as Seam50

theorem Seam50.base : Seam50.book.get 0 = Circular.first Cylinder 5 0 := rfl
