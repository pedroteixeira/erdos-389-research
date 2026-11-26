"""Smallest k >= 1 with n(n+1)...(n+k-1) | (n+k)...(n+2k-1)  (Erdős #389).

The ratio (n+k)...(n+2k-1) / (n...(n+k-1)) equals C(n+2k-1, k) / C(n+k-1, k)
... but we just test divisibility prime by prime with Legendre-style
valuations of factorial quotients:  P(a, k) = (a+k-1)!/(a-1)!.
v_p(P(n+k,k)) >= v_p(P(n,k)) for every prime p <= n+k-1.
"""
import sys
from sympy import primerange

def vfact(m, p):
    s = 0
    while m:
        m //= p
        s += m
    return s

def divides(n, k):
    # P(n,k) = (n+k-1)!/(n-1)!,  Q = (n+2k-1)!/(n+k-1)!
    for p in primerange(2, n + k):
        a = vfact(n + k - 1, p) - vfact(n - 1, p)
        if a == 0:
            continue
        b = vfact(n + 2 * k - 1, p) - vfact(n + k - 1, p)
        if b < a:
            return False
    return True

def min_k(n, limit):
    for k in range(1, limit + 1):
        if divides(n, k):
            return k
    return None

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
    for n in range(1, N + 1):
        print(n, min_k(n, LIMIT), flush=True)
