# Erdős #389 — notes

## Minimal k (OEIS A375071, offset: a(m) is our n = m + 1)

| n | k_min | checked here | Lean |
|---|---|---|---|
| 1 | 1 | min_k.py | harness ✓ |
| 2 | 5 | min_k.py | harness ✓ |
| 3 | 4 | min_k.py | harness ✓ |
| 4 | 207 | min_k.py | formal-conjectures (PR 4131); harness ✓ |
| 5 | 206 | min_k.py | harness ✓ |
| 6 | 2475 | min_k.py | harness ✓ |
| 7 | 984 | min_k.py | harness ✓ |
| 8 | 8171 | min_k.py | brute force 47 s |
| 9 | 8170 | min_k.py | |
| 10 | 45144 | min_k.py | brute force > 20 min (timed out) |
| 11 | 45143 | min_k.py | |
| 12 | 3648830 | divisibility at k only (check_oeis.py) | |
| 13 | 3648829 | divisibility at k only | |
| 14 | 7979077 | divisibility at k only | |
| 15–18 | 7979076, 58068862, 58068861, 255278295 | OEIS only | |

## Proof shapes

- **Brute force** (what the harness found for n ≤ 7): one `native_decide` on
  `∀ k < K, 1 ≤ k → ¬ A k ∣ B k` plus one on `A K ∣ B K`. Cost grows ~K^2.5
  (bignum products): n = 6 → ~2 s, n = 8 → 47 s, n = 10 → > 20 min.
- **p-adic certificate** (needed for n ≥ 10): A(n,k) = n.ascFactorial k, so
  v_p(A) = v_p((n+k−1)!) − v_p((n−1)!) via `Nat.factorial_mul_ascFactorial'`, and
  Legendre (`sub_one_mul_padicValNat_factorial`) makes each v_p O(log). For each
  k < K a prime witness p with v_p(A) > v_p(B) refutes divisibility
  (`padicValNat_dvd_iff_le`); at k = K, `Nat.factorization_prime_le_iff_dvd` over
  primes ≤ n+2K−1. All Mathlib lemmas exist in the pinned version.
