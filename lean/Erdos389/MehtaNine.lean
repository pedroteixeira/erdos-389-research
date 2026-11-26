import Mathlib

/-!
# Erdős problem #389, minimal k for n = 9

`8170` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 9`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-091303-erdos389-hard`, attempt 3) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux9

def erdosChk9 (k : ℕ) : Bool :=
  decide (∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i))

theorem erdosChk9_lt :
    (List.range 8170).all (fun k => k == 0 || !erdosChk9 k) = true := by
  native_decide

theorem erdosChk9_eq : erdosChk9 8170 = true := by
  native_decide

end Erdos389.Aux9

namespace Erdos389

open Erdos389.Aux9 in
/-- The minimal $k$ for $n = 9$ is $8170$. -/
theorem erdos_389.variants.mehta_nine :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i) }
      8170 := by
  refine ⟨⟨by norm_num, of_decide_eq_true erdosChk9_eq⟩, ?_⟩
  rintro k ⟨hk1, hk⟩
  by_contra h
  have hlt : k < 8170 := by omega
  have h1 : (k == 0 || !erdosChk9 k) = true :=
    List.all_eq_true.mp erdosChk9_lt k (List.mem_range.mpr hlt)
  have hk0 : (k == 0) = false := by
    cases k with
    | zero => omega
    | succ n => simp
  have hc : erdosChk9 k = true := decide_eq_true hk
  simp [hk0, hc] at h1

end Erdos389
