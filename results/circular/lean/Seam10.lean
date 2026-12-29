import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 1,0 as Seam10

theorem Seam10.base : Seam10.book.get 0 = Circular.first Cylinder 1 0 := rfl
