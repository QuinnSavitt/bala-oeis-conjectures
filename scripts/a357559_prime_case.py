"""Prime case M = p-1 of the uniform A357559 pattern, exact congruences predicted by the harmonic-sum expansion:
  S_m(p-1) = p^2 sum_{k=1}^{p-1} k^{m-2} U_k,  U_k = prod_{j<=k}(1-p/j) prod_{j<k}(1+p/j)^2  (p-adic units),
  U_k == 1 + p (H_{k-1} - 1/k)  (mod p^2).
Predictions for p >= m (j = m-2):
  m odd >= 5:  S_m(p-1) == 0 (mod p^4)
  m even >= 4: S_m(p-1) == 2 p^3 B_{m-2} (mod p^4)
  m = 3: S_3(p-1) == -p^3 (mod p^4);  m = 2: S_2(p-1) == -p^2 (mod p^3).
Also M = p: S_m(p) expansion (checked numerically only here)."""
from math import comb
from fractions import Fraction as Fr
from sympy import primerange, bernoulli
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
def modp(fr, p, e):   # reduce a p-integral rational mod p^e
    num, den = fr.numerator, fr.denominator
    assert den % p != 0
    return num * pow(den, -1, p ** e) % p ** e
ok = True
for p in primerange(5, 80):
    for m in range(2, 16):
        if p < m: continue
        s = S(m, p - 1)
        if m % 2 == 1 and m >= 5:
            good = s % p ** 4 == 0
        elif m % 2 == 0 and m >= 4:
            B = Fr(int(bernoulli(m - 2).p), int(bernoulli(m - 2).q))
            good = (s % p ** 4) == modp(2 * p ** 3 * B, p, 4)
        elif m == 3:
            good = (s + p ** 3) % p ** 4 == 0
        else:
            good = (s + p ** 2) % p ** 3 == 0
        if not good:
            ok = False; print("FAIL", p, m, vp(s, p))
print("all predicted congruences for M=p-1 hold (5<=p<80, 2<=m<=15, p>=m):", ok)
# first-order expansion check: S_m(p-1)/p^2 == sum k^{m-2} + p (sum k^{m-2} H_{k-1} - sum k^{m-3})  mod p^2
ok2 = True
for p in primerange(5, 40):
    H = [Fr(0)]
    for k in range(1, p): H.append(H[-1] + Fr(1, k))
    for m in range(2, 12):
        lhs = (S(m, p - 1) // p ** 2) % p ** 2
        rhs = sum(Fr(k ** (m - 2)) * (1 + p * (H[k - 1] - Fr(1, k))) for k in range(1, p))
        if lhs != modp(rhs, p, 2): ok2 = False; print("expansion FAIL", p, m)
print("first-order expansion identity holds:", ok2)
# M = p: valuations
print("v_p(S_m(p)) for p in 5..37, m=2..12:")
for m in range(2, 13):
    print(f"  m={m}:", [(p, vp(S(m, p), p)) for p in primerange(5, 38)])
