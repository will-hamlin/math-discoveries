import Cazenave.HubFirst
import Cazenave.HubSecond

namespace RankBounds
open scoped Classical

theorem answered : Goal := by
  exact ⟨⟨Vtx 2 100, inferInstance, inferInstance, inferInstance,
    hub 2 100, inferInstance, first⟩,
    ⟨Vtx 63 128, inferInstance, inferInstance, inferInstance,
    hub 63 128, inferInstance, second⟩⟩

end RankBounds
