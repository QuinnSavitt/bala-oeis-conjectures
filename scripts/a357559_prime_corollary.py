"""Corollary of Theorem P1: for odd m>=5 and ANY prime p=2n+1 (also p<=m): p^4 | C_m S_m(p-1), where C_m = prod of odd primes <= m.
Mechanism for p <= m: p | C_m and v_p(S_m(p-1)) >= 3 because S_m(p-1)/p^2 == Sigma_{m-2} == 0 (mod p) as (p-1) does not divide the odd number m-2.
Also for even m>=4: p^3 | C_m S_m(p-1) for every odd prime p."""
from math import comb
from sympy import primerange
def S(m, n): return sum((-1)**(n+k)*k**m*comb(n, k)*comb(n+k, k)**2 for k in range(n+1))
def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
ok3 = all(vp(S(m, p-1), p) + (1 if p <= m else 0) >= 4 for m in range(5, 30, 2) for p in primerange(3, 60))
ok2 = all(vp(S(m, p-1), p) + (1 if p <= m else 0) >= 3 for m in range(4, 30, 2) for p in primerange(3, 60))
print("odd m in [5,29], primes p<60: p^4 | C_m S_m(p-1):", ok3)
print("even m in [4,28], primes p<60: p^3 | C_m S_m(p-1):", ok2)
print("p<=m cases, odd m: min v_p(S_m(p-1)) =", min(vp(S(m, p-1), p) for m in range(5, 30, 2) for p in primerange(3, 30) if p <= m))
print("p<=m cases, even m: min v_p(S_m(p-1)) =", min(vp(S(m, p-1), p) for m in range(4, 30, 2) for p in primerange(3, 30) if p <= m), "(2 expected when (p-1)|(m-2))")
