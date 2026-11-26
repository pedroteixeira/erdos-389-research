-- @theorem: erdos_389.variants.mehta_one
-- @source: new — minimal k for n = 1 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 1$ is $1$. -/
theorem erdos_389.variants.mehta_one :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (1 + i) ∣ ∏ i ∈ Finset.range k, (1 + k + i) }
      1 := by
  sorry

end Erdos389
