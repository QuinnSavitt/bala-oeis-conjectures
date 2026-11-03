"""Certify Theorem N (negative moments, prime case).  Inputs checked numerically:
 (a) H_{p-1}^{(b)} = sum_{k<p} k^{-b}:  == 0 mod p for 1<=b<=p-2;  == 0 mod p^2 for odd b, p > b+2;  == b/(b+1) p B_{p-1-b} mod p^2 for even b, p > b+2.
 (b) sum_{k<p} k^{-b} H_{k-1} == B_{p-1-b} mod p  for 1<=b<=p-3  (= (-1)^b B_{p-1-b}; Zhao's H(1,b)).
 Theorem: p > m+4: odd m: S_{-m}(p-1) == 0 mod p^4;  even m: S_{-m}(p-1) == (2m+5)/(m+3) p^3 B_{p-3-m} mod p^4.
 Also m=1 (A357560): p>=7 gives p^4; m=3 (A357561): p^4 for p=5 and p>=11."""
from fractions import Fraction as Fr
from math import comb
from sympy import primerange, bernoulli
def inv(a, q): return pow(a, -1, q)
def S(m, n): return sum(Fr((-1) ** (n + k) * comb(n, k) * comb(n + k, k) ** 2, k ** m) for k in range(1, n + 1))
def vp_frac(x, p):
    if x == 0: return 99
    n, d = x.numerator, x.denominator; v = 0
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v
def bmod(j, q):
    b = bernoulli(j); return (int(b.p) * inv(int(b.q), q)) % q
okA = okB = okT = True
for p in primerange(5, 120):
    p2, p4 = p * p, p ** 4
    H1 = [0] * p
    for k in range(1, p): H1[k] = (H1[k - 1] + inv(k, p2)) % p2
    for b in range(1, p - 1):
        Sb = sum(pow(inv(k, p2), b, p2) for k in range(1, p)) % p2
        if Sb % p != 0: okA = False; print("fail (a) mod p", p, b)
        if p > b + 2:
            if b % 2 == 1 and Sb != 0: okA = False; print("fail (a) odd", p, b)
            if b % 2 == 0 and Sb != (b * inv(b + 1, p2) * p * bmod(p - 1 - b, p2)) % p2: okA = False; print("fail (a) even", p, b)
        if b <= p - 3:
            Spb = sum(pow(inv(k, p2), b, p2) * H1[k - 1] for k in range(1, p)) % p
            if Spb != bmod(p - 1 - b, p): okB = False; print("fail (b)", p, b)
    for m in range(1, 11):
        if p <= m + 4: continue
        s = S(m, p - 1); x = (s.numerator * inv(s.denominator, p4)) % p4
        if m % 2 == 1:
            if x != 0: okT = False; print("fail T odd", p, m)
        else:
            pred = ((2 * m + 5) * inv(m + 3, p4) * p ** 3 * bmod(p - 3 - m, p4)) % p4
            if x != pred: okT = False; print("fail T even", p, m, x, pred)
print("classical input (a):", okA, " input (b):", okB, " Theorem N residues (p<120, m<=10):", okT)
print("A357560 (m=1): v_p >= 4 for all primes 7<=p<200:", all(vp_frac(S(1, p - 1), p) >= 4 for p in primerange(7, 200)), "; p=5:", vp_frac(S(1, 4), 5))
print("A357561 (m=3): v_p >= 4 for p=5 and 11<=p<200:", vp_frac(S(3, 4), 5) >= 4 and all(vp_frac(S(3, p - 1), p) >= 4 for p in primerange(11, 200)), "; p=7:", vp_frac(S(3, 6), 7))
print("even m irregular check: v_p = 4 iff p | (2m+5) B_{p-3-m} numerator:",
      all((vp_frac(S(m, p - 1), p) >= 4) == (((2 * m + 5) * bmod(p - 3 - m, p)) % p == 0) for m in (2, 4, 6, 8) for p in primerange(m + 5, 120)))
