-- @theorem: erdos_389.variants.mehta_six
-- @source: new — minimal k for n = 6 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 6$ is $2475$. -/
theorem erdos_389.variants.mehta_six :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i) }
      2475 := by
  sorry

end Erdos389
