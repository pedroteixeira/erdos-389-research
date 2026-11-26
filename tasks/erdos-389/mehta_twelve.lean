-- @theorem: erdos_389.variants.mehta_twelve
-- @source: new — minimal k for n = 12 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 12$ is $3648830$. -/
theorem erdos_389.variants.mehta_twelve :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (12 + i) ∣ ∏ i ∈ Finset.range k, (12 + k + i) }
      3648830 := by
  sorry

end Erdos389
