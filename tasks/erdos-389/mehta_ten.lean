-- @theorem: erdos_389.variants.mehta_ten
-- @source: new — minimal k for n = 10 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 10$ is $45144$. -/
theorem erdos_389.variants.mehta_ten :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (10 + i) ∣ ∏ i ∈ Finset.range k, (10 + k + i) }
      45144 := by
  sorry

end Erdos389
