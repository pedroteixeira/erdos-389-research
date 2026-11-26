-- @theorem: erdos_389.variants.mehta_nine
-- @source: new — minimal k for n = 9 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 9$ is $8170$. -/
theorem erdos_389.variants.mehta_nine :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i) }
      8170 := by
  sorry

end Erdos389
