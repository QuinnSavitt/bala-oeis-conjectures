"""Contiguity relations and Gosper certificates for m = 4, 5 (first instances of Bala's conjectures 2, 3).
D(M) S_m(M) = P(M) A_M + Q(M) A_{M-1}; certificate g/F = k^3 P(M,k)/(M+k)^2 with P of total degree <= m+1."""
import sympy as sp
from math import comb
from fractions import Fraction as Fr
M, k = sp.symbols('M k')
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
A = [S(0, n) for n in range(90)]
def fit(m, d):
    rows = 3 * (d + 1) + 8
    Mat = [[Fr(S(m, n) * n ** j) for j in range(d + 1)] + [Fr(-A[n] * n ** j) for j in range(d + 1)] + [Fr(-A[n - 1] * n ** j) for j in range(d + 1)] for n in range(1, 1 + rows)]
    ns = sp.Matrix(Mat).nullspace()
    if not ns: return None
    v = ns[0]
    D = sum(v[j] * M ** j for j in range(d + 1)); P = sum(v[d + 1 + j] * M ** j for j in range(d + 1)); Q = sum(v[2 * (d + 1) + j] * M ** j for j in range(d + 1))
    # normalise to integer coefficients
    den = sp.lcm([sp.fraction(sp.nsimplify(c))[1] for c in list(v)])
    D, P, Q = sp.expand(D * den), sp.expand(P * den), sp.expand(Q * den)
    g = sp.gcd(sp.gcd(sp.Poly(D, M), sp.Poly(P, M)), sp.Poly(Q, M))
    return sp.factor(D), sp.factor(P), sp.factor(Q)
prev = M * (k - M) / (M + k) ** 2
nxt = -(M - k) * (M + k + 1) ** 2 / (k + 1) ** 3
for m in (4, 5):
    for d in range(1, 10):
        res = fit(m, d)
        if res: break
    D, P, Q = res
    print(f"m={m}: D = {D}\n   P = {P}\n   Q = {Q}")
    ok = all(D.subs(M, n) * S(m, n) == P.subs(M, n) * A[n] + Q.subs(M, n) * A[n - 1] for n in range(1, 80))
    print("   exact for M<80:", ok)
    r = sp.together(D * k ** m - P - Q * prev)
    deg = 2 * m - 2
    cs = []; Pk = 0
    for i in range(deg + 1):
        for j in range(deg + 1 - i):
            c = sp.Symbol(f'c_{i}_{j}'); cs.append(c); Pk += c * M ** i * k ** j
    R = k ** 3 * Pk / (M + k) ** 2
    num = sp.expand(sp.numer(sp.together(R.subs(k, k + 1) * nxt - R - r)))
    sol = sp.solve(sp.Poly(num, M, k).coeffs(), cs, dict=True)
    if sol:
        Ps = sp.expand(Pk.subs(sol[0]).subs({c: 0 for c in cs}))
        chk = sp.simplify(sp.together((k ** 3 * Ps / (M + k) ** 2).subs(k, k + 1) * nxt - k ** 3 * Ps / (M + k) ** 2 - r)) == 0
        print(f"   certificate P(M,k) = {Ps}\n   verified: {chk}")
    else:
        print("   no certificate of this shape")
