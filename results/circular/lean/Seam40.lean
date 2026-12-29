import Table

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_seam "../table.txt" for Cylinder with 4,0 as Seam40

theorem Seam40.base : Seam40.book.get 0 = Circular.first Cylinder 4 0 := rfl
