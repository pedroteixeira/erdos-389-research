"""Certificates for `lean/Erdos389/Exists.lean`: a witness k for every n <= 35.

For each n, N = n + k - 1 and a = n - 1. The governors are N, N-1, ..., N - ceil(a/2) + 1;
the certificate is the prime factorization of each (sympy's factorint). Lean re-checks every
number (products, primality by trial division, Legendre's inequality at each prime), so a
wrong factorization here would only make the Lean build fail.

    python3 certs.py           # check every witness in Python, two ways
    python3 certs.py --write   # also regenerate lean/Erdos389/Exists.lean

The Python check is independent of the governor criterion: Legendre's inequality at every
prime <= a and every prime factor of 2N, 2N-1, ..., 2N-a+1 (the primes of C(2N, a); any
other prime divides neither side's excess). It also checks that restricting to the
governors' primes gives the same verdict.
"""
import sys
from pathlib import Path
from sympy import factorint, primerange

# n <= 29: OEIS A375071, a(n-1) (offset 0), b-file read 2026-11-26.
A375071 = [1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143, 3648830, 3648829,
           7979077, 7979076, 58068862, 58068861, 255278295, 255278294, 1019547825,
           1019547824, 17609764973, 17609764972, 1070858041562, 1070858041561,
           5048891644621, 5048891644620, 18253129921815, 18253129921814]
WITNESS = {n: A375071[n - 1] for n in range(1, 30)}
# n = 30..35: upper-bound witnesses from Leandre Jack's erdos-computations, e389/README.md
# (table "Values that remain upper bounds only", with the corrected n = 34, 35).
WITNESS.update({30: 359503904702161, 31: 359503904702160, 32: 2394789405254690,
                33: 2394789405254689, 34: 20021368432952066, 35: 20021368432952065})


def vfact(x, p):
    s = 0
    while x:
        x //= p
        s += x
    return s


def legendre_ok(a, N, p):
    """2 v_p(N!) <= v_p(a!) + v_p((2N - a)!)."""
    return 2 * vfact(N, p) <= vfact(a, p) + vfact(2 * N - a, p)


def governors(n, k):
    a, N = n - 1, n + k - 1
    return [N - i for i in range((a + 1) // 2)]


def check(n, k):
    a, N = n - 1, n + k - 1
    primes = set(primerange(2, a + 1))
    for j in range(a):
        primes |= set(factorint(2 * N - j))
    full = all(legendre_ok(a, N, p) for p in primes)
    gov = {p for g in governors(n, k) for p in factorint(g)}
    crit = all(legendre_ok(a, N, p) for p in gov)
    return full, crit


def lean_cert(n, k):
    rows = ["[" + ", ".join(f"({p}, {e})" for p, e in sorted(factorint(g).items())) + "]"
            for g in governors(n, k)]
    return "[" + ",\n    ".join(rows) + "]"


HEADER = """\
import Erdos389.Governors

/-!
# Erdős problem #389: a witness `k` for every `n ≤ 35`

For each `n ≤ 35`, `good_n : Good n k` for an explicit `k`, proved by the governor criterion
(`Erdos389.Governors`): a certificate lists the prime factorization of each governor
`N, N-1, …, N-⌈(n-1)/2⌉+1` (`N = n + k - 1`), and the kernel checks the products, the
primality of every factor (trial division) and Legendre's inequality at each of those primes
(`decide +kernel`; no `native_decide`, so the compiler is not trusted here).

The witnesses `k`:
* `n ≤ 29`: OEIS A375071's terms a(n-1) (offset 0), the least `k` (minimality is not proved
  here; for `n ≤ 12` it is: `n = 4` upstream's `mehta_four`, the others in the `Mehta*`
  modules, `n = 5–12` with `native_decide`);
* `n = 30, …, 35`: upper-bound witnesses from Leandre Jack's `erdos-computations`
  (`e389/README.md`, the table of upper bounds, with the corrected values for `n = 34, 35`).
  They are not known to be least.

The certificates were produced by `problems/erdos-389/certs.py` (sympy's `factorint`); Lean
trusts none of that, it re-checks every number.
-/

namespace Erdos389

"""

FOOTER = """\
/-- **Erdős #389 holds for every `n ≤ 35`**: the body of formal-conjectures'
`Erdos389.erdos_389`, restricted to `n ≤ 35`. -/
theorem exists_of_le_35 : ∀ n, 1 ≤ n → n ≤ 35 →
    ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n h1 h35
  interval_cases n
"""


def lean_file():
    out = [HEADER]
    for n in range(1, 36):
        k = WITNESS[n]
        out.append(f"theorem good_{n} : Good {n} {k} :=\n  good_of_certOK {n - 1} {k}\n"
                   f"    {lean_cert(n, k)}\n    (by decide +kernel)\n\n")
    out.append(FOOTER)
    out += [f"  \u00b7 exact \u27e8{WITNESS[n]}, by norm_num, good_{n}\u27e9\n" for n in range(1, 36)]
    out.append("\nend Erdos389\n")
    return "".join(out)


if __name__ == "__main__":
    bad = 0
    for n in range(1, 36):
        k = WITNESS[n]
        full, crit = check(n, k)
        bad += not (full and crit)
        print(n, k, "divides" if full else "FAILS", "| governors agree" if full == crit else "| MISMATCH")
    # The n = 34, 35 values first posted on the forum (corrected in Leandre Jack's README).
    for n, k in [(34, 20021368432952132), (35, 20021368432952131)]:
        a, N = n - 1, n + k - 1
        primes = set(primerange(2, a + 1))
        for j in range(a):
            primes |= set(factorint(2 * N - j))
        bad_p = sorted(p for p in primes if not legendre_ok(a, N, p))
        print(f"forum value n={n} k={k}: fails at {len(bad_p)} primes, smallest {bad_p[0]}")
    # The shift counterexample of erdosproblemaday.com/day/389-shift-lemma-refuted:
    # (4, 987) works, (5, 986) (same N) does not; good_shift says only primes p <= 4 can break it.
    for n, k in [(4, 987), (5, 986)]:
        a, N = n - 1, n + k - 1
        primes = set(primerange(2, a + 1))
        for j in range(a):
            primes |= set(factorint(2 * N - j))
        print(f"shift example n={n} k={k}: failing primes {sorted(p for p in primes if not legendre_ok(a, N, p))}")
    if "--write" in sys.argv:
        path = Path(__file__).resolve().parents[2] / "lean/Erdos389/Exists.lean"
        path.write_text(lean_file())
        print("wrote", path)
    sys.exit(1 if bad else 0)
