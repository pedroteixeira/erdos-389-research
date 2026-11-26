-- @theorem: erdos_389.variants.mehta_nine
-- @source: new — minimal k for n = 9 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 9$ is $8170$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i) }
      8170 := by sorry

section MathLeanHelpers
def erdosChk9 (k : ℕ) : Bool :=
  decide (∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i))

theorem erdosChk9_lt :
    (List.range 8170).all (fun k => k == 0 || !erdosChk9 k) = true := by
  native_decide

theorem erdosChk9_eq : erdosChk9 8170 = true := by
  native_decide
end MathLeanHelpers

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

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_nine

#print axioms erdos_389.variants.mehta_nine
