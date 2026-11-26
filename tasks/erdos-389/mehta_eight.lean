-- @theorem: erdos_389.variants.mehta_eight
-- @source: new — minimal k for n = 8 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 8$ is $8171$. -/
theorem erdos_389.variants.mehta_eight :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i) }
      8171 := by
  sorry

end Erdos389
