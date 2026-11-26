"""Check that the OEIS A375071 value is a solution (divisibility holds at k) for larger n.
Minimality for these n is not re-checked here (min_k.py does it up to n = 11)."""
import sys
from sympy import primerange
from min_k import vfact

OEIS = {12: 3648830, 13: 3648829, 14: 7979077, 15: 7979076}
for n, k in OEIS.items():
    if len(sys.argv) > 1 and str(n) not in sys.argv[1:]:
        continue
    bad = next((p for p in primerange(2, n + k)
                if vfact(n + 2*k - 1, p) - vfact(n + k - 1, p) < vfact(n + k - 1, p) - vfact(n - 1, p)), None)
    print(n, k, "divides" if bad is None else f"fails at p={bad}", flush=True)
