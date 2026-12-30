import Make

/-! Each bit set in plane k must be exactly the set of positions
of value k. The test is evaluated by the kernel. -/
namespace PileCodes
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def planes : List Nat := fourPileData

theorem checked_planes : check grid planes=true := by decide +kernel

theorem corner_scores :
    ((0,0,0,0)::deltas).map (fun p => query planes (corner p)) =
    [15,0,14,13,10,8,3,12,2,4,11,1,7,9,5,6] := by decide +kernel

end PileCodes
