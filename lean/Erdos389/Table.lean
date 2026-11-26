import Erdos389.Defs
import Erdos389.MehtaOne
import Erdos389.MehtaTwo
import Erdos389.MehtaThree
import Erdos389.MehtaFive
import Erdos389.MehtaSix
import Erdos389.MehtaSeven
import Erdos389.MehtaEight
import Erdos389.MehtaNine
import Erdos389.MehtaTen
import Erdos389.MehtaEleven
import Erdos389.MehtaTwelve

/-!
# The table, against the single definition

Each per-`n` theorem was stated by hand (copying `mehta_four`'s shape and changing `n` and
`K`). Here Lean checks that every one of them is exactly `LeastK n K` for the intended `n`
and `K`, so a hand-copied statement that drifted (wrong `n`, wrong product, a weaker set)
would fail to compile. `K` is OEIS A375071's term a(n-1) (the sequence has offset 0).
-/

namespace Erdos389

theorem table :
    LeastK 1 1 ∧ LeastK 2 5 ∧ LeastK 3 4 ∧ LeastK 5 206 ∧ LeastK 6 2475 ∧ LeastK 7 984 ∧
    LeastK 8 8171 ∧ LeastK 9 8170 ∧ LeastK 10 45144 ∧ LeastK 11 45143 ∧
    LeastK 12 3648830 :=
  ⟨erdos_389.variants.mehta_one, erdos_389.variants.mehta_two,
    erdos_389.variants.mehta_three, erdos_389.variants.mehta_five,
    erdos_389.variants.mehta_six, erdos_389.variants.mehta_seven,
    erdos_389.variants.mehta_eight, erdos_389.variants.mehta_nine,
    erdos_389.variants.mehta_ten, erdos_389.variants.mehta_eleven,
    erdos_389.variants.mehta_twelve⟩

/-- So the problem's existential holds for every `n ≤ 12`. -/
theorem exists_of_le_twelve : ∀ n, 1 ≤ n → n ≤ 12 →
    ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n h1 h12
  obtain ⟨t1, t2, t3, t5, t6, t7, t8, t9, t10, t11, t12⟩ := table
  interval_cases n
  · exact t1.exists
  · exact t2.exists
  · exact t3.exists
  · exact ⟨207, by norm_num, by native_decide⟩
  · exact t5.exists
  · exact t6.exists
  · exact t7.exists
  · exact t8.exists
  · exact t9.exists
  · exact t10.exists
  · exact t11.exists
  · exact t12.exists

end Erdos389
