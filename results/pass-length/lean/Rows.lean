import Table
namespace Pass.Nim
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem all_rows : rows.all valid=true := by decide +kernel

end Pass.Nim
