-- @theorem: erdos_389.variants.mehta_two
-- @source: new — minimal k for n = 2 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 2$ is $5$. -/
theorem erdos_389.variants.mehta_two :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (2 + i) ∣ ∏ i ∈ Finset.range k, (2 + k + i) }
      5 := by
  sorry

end Erdos389
