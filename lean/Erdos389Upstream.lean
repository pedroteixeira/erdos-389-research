import Erdos389.Defs
import Erdos389.Exists
import FormalConjectures.ErdosProblems.«389»

/-!
# `LeastK` against the statements in google-deepmind/formal-conjectures

Checked against the upstream file itself, so a change upstream breaks this build:

* upstream `erdos_389.variants.mehta_four` (proved there) is exactly `LeastK 4 207`;
* `LeastK` produces witnesses of the upstream main statement `erdos_389`
  (stated there with `sorry`; only its *type* is used here);
* `exists_of_le_35` is the body of upstream `erdos_389` for `n ≤ 35`: with it, the upstream
  statement follows from its cases `n ≥ 36` alone.
-/

namespace Erdos389

/-- formal-conjectures' `mehta_four` is our `LeastK 4 207`, by definition. -/
theorem leastK_four_upstream : LeastK 4 207 := erdos_389.variants.mehta_four

/-- If every `n ≥ 1` has a least witness, the upstream main statement follows. The goal is
upstream `erdos_389`'s own type, read with `type_of%`. -/
theorem upstream_main_of_leastK (h : ∀ n ≥ 1, ∃ K, LeastK n K) :
    type_of% @erdos_389 :=
  fun n hn => (h n hn).elim fun _ hK => hK.exists

/-- `exists_of_le_35` proves the `n ≤ 35` cases of upstream `erdos_389`: what is left is
`n ≥ 36`.
The goal is upstream `erdos_389`'s own type, read with `type_of%`, so a body that differed from
ours would not typecheck. -/
theorem upstream_main_of_ge_36
    (h : ∀ n ≥ 36, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)) :
    type_of% @erdos_389 :=
  fun n hn => if h35 : n ≤ 35 then exists_of_le_35 n hn h35 else h n (by omega)

end Erdos389
