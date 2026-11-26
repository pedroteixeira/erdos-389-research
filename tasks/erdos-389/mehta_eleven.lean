-- @theorem: erdos_389.variants.mehta_eleven
-- @source: new — minimal k for n = 11 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 11$ is $45143$. -/
theorem erdos_389.variants.mehta_eleven :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (11 + i) ∣ ∏ i ∈ Finset.range k, (11 + k + i) }
      45143 := by
  sorry

end Erdos389
