"""Negative moments S_{-m}(p-1) = sum_{k=1}^{p-1} (-1)^(p-1+k) k^{-m} C(p-1,k) C(p-1+k,k)^2  (Bala A357560: m=1, A357561: m=3).
Bala's conjectures: even m>=2: p^3 | S_{-m}(p-1) for p > m+3; odd m>=1: p^4 | S_{-m}(p-1) for p > m+4.
Predicted mechanism (as in Proof prime case.md): S_{-m}(p-1) = p^2 sum_k k^{-m-2} U_k, U_k = 1 + p(H_{k-1} - 1/k) + O(p^2),
so S/p^2 = Sig(-m-2) + p (Sig'(-m-2) - Sig(-m-3)) mod p^2, Sig(j) = sum k^j, Sig'(j) = sum k^j H_{k-1}  (p-adic, k<p)."""
from fractions import Fraction as Fr
from math import comb
from sympy import primerange, bernoulli, Rational
def vp_frac(x, p):
    if x == 0: return 99
    n, d = x.numerator, x.denominator; v = 0
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v
def S(m, n):   # m may be negative
    return sum(Fr((-1) ** (n + k) * comb(n, k) * comb(n + k, k) ** 2, k ** (-m)) if m < 0 else Fr((-1)**(n+k)*k**m*comb(n,k)*comb(n+k,k)**2) for k in range(1, n + 1))
print("v_p(S_{-m}(p-1)) for p<110, m=1..8   (Bala: even m -> >=3 for p>m+3, odd m -> >=4 for p>m+4)")
bad = []
for m in range(1, 9):
    row = []
    for p in primerange(5, 110):
        v = vp_frac(S(-m, p - 1), p); row.append((p, v))
        want = 3 if m % 2 == 0 else 4
        thr = m + 3 if m % 2 == 0 else m + 4
        if p > thr and v < want: bad.append((m, p, v))
    print(f"m={m}:", row[:14], "...")
print("violations of Bala's conjectures:", bad)
# residue prediction mod p^4 for even m: S = p^2 Sig(-m-2) + p^3 (Sig'(-m-2) - Sig(-m-3)) mod p^4 ; check exactly
def inv(a, p2): return pow(a, -1, p2)
ok = True
for m in range(1, 9):
    for p in primerange(max(7, m + 5), 80):
        p2, p4 = p * p, p ** 4
        Sig = lambda j: sum(pow(k, j, p2) if j >= 0 else pow(inv(k, p2), -j, p2) for k in range(1, p)) % p2
        H = [0] * p
        for k in range(1, p): H[k] = (H[k - 1] + inv(k, p2)) % p2
        Sigp = lambda j: sum((pow(inv(k, p2), -j, p2) * H[k - 1]) for k in range(1, p)) % p2
        pred = (p2 * Sig(-m - 2) + p ** 3 * (Sigp(-m - 2) - Sig(-m - 3))) % p4
        s = S(-m, p - 1); num = s.numerator % p4; den = inv(s.denominator, p4)
        actual = (num * den) % p4
        if actual != pred: ok = False; print("mismatch", m, p, actual, pred)
print("residue formula mod p^4 exact for m<=8, p<80:", ok)
# identify the residue for even m: S/p^3 mod p vs Bernoulli:  conjecture S_{-m}(p-1) = c * p^3 * B_{p-1-(m+2)}?  print S/p^3 mod p and B_{p-3-m} mod p
print("even m: (S/p^3 mod p, B_{p-3-m} mod p, ratio)")
for m in (2, 4, 6):
    out = []
    for p in primerange(m + 5, 60):
        s = S(-m, p - 1); x = (s.numerator * inv(s.denominator, p ** 4)) % p ** 4
        r = (x // p ** 3) % p
        b = bernoulli(p - 3 - m); bm = (int(b.p) * inv(int(b.q), p)) % p
        out.append((p, r, bm, (r * inv(bm, p)) % p if bm else None))
    print(f" m={m}:", out)
