-- @theorem: s_twenty_eight
-- @source: formal-conjectures FormalConjectures/ErdosProblems/955.lean
-- @category: test
-- @proof_lines: 1
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 955

*References:*
- [erdosproblems.com/955](https://www.erdosproblems.com/955)
- [EGPS90] Erdős, P. and Granville, A. and Pomerance, C. and Spiro, C., On the normal behavior of
  the iterates of some arithmetic functions. Analytic number theory (Allerton Park, IL, 1989)
  (1990), 165-204.
- [Er73b] Erdős, P., Über die Zahlen der Form $\sigma(n) - n$ und $n - \phi(n)$. Elem. Math.
  (1973), 83--86.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [PPT18] Pollack, Paul and Pomerance, Carl and Thompson, Lola, Divisor-sum fibers. Mathematika
  (2018), 330--342.
- [Po14b] Pollack, Paul, Some arithmetic properties of the sum of proper divisors and the sum of
  prime divisors. Illinois J. Math. (2014), 125--147.
- [PoPo16] Pollack, Paul and Pomerance, Carl, Some problems of Erdős on the sum-of-divisors
  function. Trans. Amer. Math. Soc. Ser. B (2016), 1--26.
- [Tr15] Troupe, Lee, On the number of prime factors of values of the sum-of-proper-divisors
  function. J. Number Theory (2015), 120--135.
- [Tr20] Troupe, Lee, Divisor sums representable as the sum of two squares. Proc. Amer. Math. Soc.
  (2020), 4189--4202.
-/

@[expose] public section

open Nat Filter
open scoped ArithmeticFunction ArithmeticFunction.sigma Topology

namespace Erdos955

/--
Let $s(n)=\sigma(n)-n=\sum_{\substack{d\mid n\\ d<n}}d$ be the sum of proper divisors function.
-/
def s (n : ℕ) : ℕ := σ 1 n - n

@[category test, AMS 11]
theorem s_one : s 1 = 0 := by decide

@[category test, AMS 11]
theorem s_two : s 2 = 1 := by decide

@[category test, AMS 11]
theorem s_six : s 6 = 6 := by decide

@[category test, AMS 11]
theorem s_twelve : s 12 = 16 := by decide

@[category test, AMS 11]
theorem __mathlean_ref : s 28 = 28 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem s_twenty_eight : s 28 = 28 := by
  first
  | decide
  | native_decide

example : type_of% @__mathlean_ref := @s_twenty_eight

#print axioms s_twenty_eight
