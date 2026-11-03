"""(1) M=p, m=2: S_2(p) == 2 p^2 (mod p^3) (the k=p term 4p^2 was omitted before).
(2) Irregular-prime check of  S_m(p-1) == 2 p^3 B_{m-2} (mod p^4), m even:  v_p(S_m(p-1)) >= 4 iff p | numerator(B_{m-2}).
    (37, m=34): 37 | num(B_32);  (691, m=14): 691 | num(B_12);  (59, m=46): 59 | num(B_44).  Control: regular pairs give exactly 3."""
from math import comb
from sympy import primerange, bernoulli
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
print("M=p, m=2:", all((S(2, p) - 2 * p * p) % p ** 3 == 0 for p in primerange(5, 80)))
for p, m in [(37, 34), (691, 14), (59, 46), (37, 36), (101, 70), (103, 26)]:
    b = bernoulli(m - 2)
    print(f"p={p}, m={m}: p | num(B_{m-2})? {int(b.p) % p == 0};  v_p(S_m(p-1)) = {vp(S(m, p - 1), p)}  (predicted {3 + vp(int(b.p), p)})")
