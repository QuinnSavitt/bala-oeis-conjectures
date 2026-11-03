"""Corrected/extended prime-case predictions (harmonic-sum expansion), tested exactly.
M = p-1 (p >= m):  m odd >= 5: S_m(p-1) == 0 (p^4);  m even >= 4: S_m(p-1) == 2 p^3 B_{m-2} (p^4);  m=3: == p^3 (p^4);  m=2: == -p^2 (p^3).
M = p   (p > m):   m odd >= 3: S_m(p) == 2 p^2 B_{m-1} (p^3);  m even >= 4: S_m(p) == 0 (p^3);  m=2: S_2(p) == -2 p^2 (p^3)."""
from math import comb
from fractions import Fraction as Fr
from sympy import primerange, bernoulli
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
def Bn(n): b = bernoulli(n); return Fr(int(b.p), int(b.q))
def modp(fr, p, e):
    return fr.numerator * pow(fr.denominator, -1, p ** e) % p ** e
fails = []
for p in primerange(5, 80):
    for m in range(2, 16):
        if p >= m:
            s = S(m, p - 1)
            if m % 2 and m >= 5: pred = 0
            elif m % 2 == 0 and m >= 4: pred = modp(2 * p ** 3 * Bn(m - 2), p, 4)
            elif m == 3: pred = p ** 3
            else: pred = None
            if pred is not None and s % p ** 4 != pred: fails.append(("M=p-1", p, m))
            if m == 2 and (s + p ** 2) % p ** 3: fails.append(("M=p-1", p, m))
        if p > m:
            s = S(m, p)
            if m % 2 and m >= 3: pred = modp(2 * p ** 2 * Bn(m - 1), p, 3)
            elif m % 2 == 0 and m >= 4: pred = 0
            else: pred = (-2 * p ** 2) % p ** 3
            if s % p ** 3 != pred: fails.append(("M=p", p, m))
print("failures:", fails)
print("all prime-case congruences hold (5<=p<80, 2<=m<=15):", not fails)
