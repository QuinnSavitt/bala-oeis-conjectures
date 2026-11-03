"""Exponent profile of S_m(M) = sum_k (-1)^(M+k) k^m C(M,k) C(M+k,k)^2 (A357559 family).
For each m, find the largest a,b with M^a (M+1)^b | c S_m(M) for all M<=N, for c in {1, 2, 6, 30, 210, ...}."""
from math import comb, gcd
from sympy import primerange, factorint
N = 160
A = {}
def F(M, k): return (-1) ** (M + k) * comb(M, k) * comb(M + k, k) ** 2
S = {}
for M in range(1, N + 1):
    Fs = [F(M, k) for k in range(M + 1)]
    for m in range(0, 13):
        S[(m, M)] = sum(k ** m * f for k, f in zip(range(M + 1), Fs))
def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
def minexp(m, base, c):  # min over M of floor(v_p(c S_m(M)) / v_p(base(M))) over primes p | base(M)
    best = 99
    worst = None
    for M in range(2, N + 1):
        b = base(M)
        for p in factorint(b):
            e = vp(c * S[(m, M)], p) // vp(b, p)
            if e < best: best, worst = e, (M, p)
    return best, worst
for m in range(1, 13):
    row = []
    for c in (1, 2, 6, 30, 210, 2310, 30030):
        a, wa = minexp(m, lambda M: M, c)
        b, wb = minexp(m, lambda M: M + 1, c)
        row.append(f"c={c}: M^{a}(M+1)^{b}")
    print(f"m={m}: " + " | ".join(row))
# which primes are the obstruction for c=1 at M^2 and (M+1)^?
print()
for m in range(1, 13):
    bad = set()
    for M in range(2, N + 1):
        for p in factorint(M):
            if vp(S[(m, M)], p) < 2 * vp(M, p): bad.add(p)
    badb = set()
    for M in range(2, N + 1):
        for p in factorint(M + 1):
            if vp(S[(m, M)], p) < 3 * vp(M + 1, p): badb.add(p)
    print(f"m={m}: primes obstructing M^2 | S_m: {sorted(bad)};  obstructing (M+1)^3: {sorted(badb)}")
