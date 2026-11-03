"""Per-prime exponent profile: for each m and small prime p, d_p(m) = min over M with p|M of v_p(S_m(M)) - a*v_p(M) for a=2,3,4,
and the same for p | M+1. Negative d means the divisibility M^a fails at p by that much (c must absorb it)."""
from math import comb
from sympy import primerange, factorint
N = 200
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
primes = list(primerange(2, 30))
for m in range(2, 13):
    out = []
    for a in (2, 3, 4):
        dM = {p: min((vp(S[(m, M)], p) - a * vp(M, p)) for M in range(2, N + 1) if M % p == 0) for p in primes}
        dM1 = {p: min((vp(S[(m, M)], p) - a * vp(M + 1, p)) for M in range(1, N + 1) if (M + 1) % p == 0) for p in primes}
        out.append(f"a={a}: M-deficits {dict((p, d) for p, d in dM.items() if d < 0)}  (M+1)-deficits {dict((p, d) for p, d in dM1.items() if d < 0)}")
    print(f"m={m}:\n   " + "\n   ".join(out))
