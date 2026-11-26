-- @theorem: erdos_389.variants.mehta_five
-- @source: new — minimal k for n = 5 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 5$ is $206$. -/
theorem erdos_389.variants.mehta_five :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i) }
      206 := by
  sorry

end Erdos389
