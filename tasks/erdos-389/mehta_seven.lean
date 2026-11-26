-- @theorem: erdos_389.variants.mehta_seven
-- @source: new — minimal k for n = 7 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 7$ is $984$. -/
theorem erdos_389.variants.mehta_seven :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i) }
      984 := by
  sorry

end Erdos389
