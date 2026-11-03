"""(1) Verify the Apery-recurrence certificate in the F(n+1,k)-based form (for the Lean agent):
   T(k) = (n+1)^2 F(n+1,k) - (11n^2+11n+3) F(n,k) - n^2 F(n-1,k),
   g(n,k) = (n+1) k^3 (k^2-6kn-5k-11n^2-7n) / ((k+n)^2 (k+n+1)^2) * F(n+1,k),   claim g(k+1)-g(k) = T(k).
(2) Find the Gosper certificate for the m=3 contiguity relation by a polynomial ansatz:
   5(M+2)(M+3) S_3 = 3M^2(M+1)(7M^2+5M+1) A_M + M^2(M+1)(2M^2+1) A_{M-1},
   g = k^3 P(M,k)/(M+k)^2 F(M,k) with P a polynomial of total degree <= 4.
"""
import sympy as sp
from math import comb
n, k, M = sp.symbols('n k M')
# ratios
up = -(n + k + 1) ** 2 / ((n + 1 - k) * (n + 1))   # F(n+1,k)/F(n,k)
dn = n * (k - n) / (n + k) ** 2                     # F(n-1,k)/F(n,k)
nxt = lambda N: -(N - k) * (N + k + 1) ** 2 / (k + 1) ** 3   # F(N,k+1)/F(N,k)
# express everything relative to F(n+1,k):
Fn = 1 / up            # F(n,k)/F(n+1,k)
Fnm1 = dn / up         # F(n-1,k)/F(n+1,k)
T = (n + 1) ** 2 - (11 * n ** 2 + 11 * n + 3) * Fn - n ** 2 * Fnm1
Rg = (n + 1) * k ** 3 * (k ** 2 - 6 * k * n - 5 * k - 11 * n ** 2 - 7 * n) / ((k + n) ** 2 * (k + n + 1) ** 2)
chk = sp.simplify(sp.together(Rg.subs(k, k + 1) * nxt(n + 1) - Rg - T))
print("recurrence certificate (F(n+1,k)-based) holds:", chk == 0)
print("Fn =", sp.factor(Fn), " Fnm1 =", sp.factor(Fnm1))

# (2) m=3 ansatz
prev = M * (k - M) / (M + k) ** 2
r3 = 5 * (M + 2) * (M + 3) * k ** 3 - 3 * M ** 2 * (M + 1) * (7 * M ** 2 + 5 * M + 1) - M ** 2 * (M + 1) * (2 * M ** 2 + 1) * prev
deg = 4
cs = []
P = 0
for i in range(deg + 1):
    for j in range(deg + 1 - i):
        c = sp.Symbol(f'c_{i}_{j}'); cs.append(c); P += c * M ** i * k ** j
R = k ** 3 * P / (M + k) ** 2
expr = sp.together(R.subs(k, k + 1) * nxt(M) - R - r3)
num = sp.expand(sp.numer(expr))
eqs = sp.Poly(num, M, k).coeffs()
sol = sp.solve(eqs, cs, dict=True)
print("solutions:", len(sol))
if sol:
    Ps = sp.factor(P.subs(sol[0]).subs({c: 0 for c in cs}))
    print("P(M,k) =", Ps)
    print("verify:", sp.simplify(sp.together((k ** 3 * Ps / (M + k) ** 2).subs(k, k + 1) * nxt(M) - k ** 3 * Ps / (M + k) ** 2 - r3)) == 0)
