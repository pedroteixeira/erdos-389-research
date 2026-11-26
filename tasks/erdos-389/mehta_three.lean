-- @theorem: erdos_389.variants.mehta_three
-- @source: new — minimal k for n = 3 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 3$ is $4$. -/
theorem erdos_389.variants.mehta_three :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (3 + i) ∣ ∏ i ∈ Finset.range k, (3 + k + i) }
      4 := by
  sorry

end Erdos389
