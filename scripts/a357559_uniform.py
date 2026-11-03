"""Uniform pattern for A357559 conjectures 2-3.
(1) For odd m up to 21: which primes p obstruct (M+1)^4 | S_m(M)?  (3 was irregular for m=5,11.)  Also 3-adic deficit detail.
(2) Special case M = p-1 (p prime): v_p(S_m(p-1)) for odd m >= 5 and even m >= 4 (Straub-type statement)."""
from math import comb
from sympy import primerange, factorint, isprime
N = 240
def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
S = {}
for M in range(1, N + 1):
    Fs = [(-1) ** (M + k) * comb(M, k) * comb(M + k, k) ** 2 for k in range(M + 1)]
    for m in range(0, 22):
        S[(m, M)] = sum(k ** m * f for k, f in zip(range(M + 1), Fs))
print("odd m: deficits for (M+1)^4 at odd primes p<40 (min over M of v_p(S)-4 v_p(M+1), only negatives):")
for m in range(5, 22, 2):
    d = {}
    for p in primerange(3, 40):
        mn = min(vp(S[(m, M)], p) - 4 * vp(M + 1, p) for M in range(1, N + 1) if (M + 1) % p == 0)
        if mn < 0: d[p] = mn
    cond = sorted(p for p in primerange(3, 40) if (m - 3) % (p - 1) == 0)
    print(f"  m={m}: deficits {d};  primes with (p-1)|(m-3): {cond};  (p-1)|(m-1): {sorted(p for p in primerange(3,40) if (m-1)%(p-1)==0)}")
print("even m: deficits for (M+1)^3 and M^3 at odd primes:")
for m in range(4, 22, 2):
    d1 = {}; d0 = {}
    for p in primerange(3, 40):
        mn = min(vp(S[(m, M)], p) - 3 * vp(M + 1, p) for M in range(1, N + 1) if (M + 1) % p == 0)
        if mn < 0: d1[p] = mn
        mn = min(vp(S[(m, M)], p) - 3 * vp(M, p) for M in range(1, N + 1) if M % p == 0)
        if mn < 0: d0[p] = mn
    print(f"  m={m}: (M+1)^3 deficits {d1}; M^3 deficits {d0}; (p-1)|(m-2): {sorted(p for p in primerange(3,40) if (m-2)%(p-1)==0)}")
# where does the 3-obstruction at M+1 occur for m=7 (which M)?
for m in (5, 7, 9, 11):
    bad = [(M + 1, vp(S[(m, M)], 3) - 4 * vp(M + 1, 3)) for M in range(1, N + 1) if (M + 1) % 3 == 0 and vp(S[(m, M)], 3) - 4 * vp(M + 1, 3) < 0]
    print(f"m={m}: 3-adic failures of (M+1)^4 at M+1 =", bad[:12])
print("special case M=p-1, p prime: v_p(S_m(p-1)):")
for m in range(2, 16):
    row = [(p, vp(S[(m, p - 1)], p)) for p in primerange(5, 60)]
    print(f"  m={m}:", row)
