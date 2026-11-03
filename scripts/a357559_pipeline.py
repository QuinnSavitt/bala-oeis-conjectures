"""Automated contiguity pipeline for S_m(M) = sum_k (-1)^(M+k) k^m C(M,k) C(M+k,k)^2 (A357559 family).
For each m: (1) find D(M) S_m = P(M) A_M + Q(M) A_{M-1} by linear algebra, (2) factor D, P, Q,
(3) find the Gosper certificate g/F = k^3 Pc(M,k)/(M+k)^2 by a linear ansatz, (4) verify symbolically.
Usage: python a357559_pipeline.py m1 m2 ...   (writes data/a357559_pipeline_m{m}.txt)"""
import sys, time
import sympy as sp
from math import comb
from fractions import Fraction as Fr
M, k = sp.symbols('M k')
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
A = [S(0, n) for n in range(140)]
def fit(m, d):
    rows = 3 * (d + 1) + 10
    Mat = [[Fr(S(m, n) * n ** j) for j in range(d + 1)] + [Fr(-A[n] * n ** j) for j in range(d + 1)] + [Fr(-A[n - 1] * n ** j) for j in range(d + 1)] for n in range(1, 1 + rows)]
    ns = sp.Matrix(Mat).nullspace()
    if len(ns) != 1: return None
    v = ns[0]
    den = sp.lcm([sp.fraction(sp.nsimplify(c))[1] for c in list(v)])
    v = [sp.nsimplify(c) * den for c in v]
    D = sum(v[j] * M ** j for j in range(d + 1)); P = sum(v[d + 1 + j] * M ** j for j in range(d + 1)); Q = sum(v[2 * (d + 1) + j] * M ** j for j in range(d + 1))
    g = sp.gcd(sp.gcd(sp.Poly(D, M), sp.Poly(P, M)), sp.Poly(Q, M)).as_expr()
    D, P, Q = sp.expand(sp.cancel(D / g)), sp.expand(sp.cancel(P / g)), sp.expand(sp.cancel(Q / g))
    if sp.Poly(D, M).LC() < 0: D, P, Q = -D, -P, -Q
    return D, P, Q
prev = M * (k - M) / (M + k) ** 2
nxt = -(M - k) * (M + k + 1) ** 2 / (k + 1) ** 3
for m in map(int, sys.argv[1:]):
    t0 = time.time()
    out = open(f"data/a357559_pipeline_m{m}.txt", "w")
    def log(s):
        print(s); out.write(s + "\n"); out.flush()
    res = None
    for d in range(1, 16):
        res = fit(m, d)
        if res: break
    D, P, Q = res
    log(f"m={m}: degree {d}\n  D = {sp.factor(D)}\n  P = {sp.factor(P)}\n  Q = {sp.factor(Q)}")
    log(f"  exact for M<120: {all(D.subs(M, n) * S(m, n) == P.subs(M, n) * A[n] + Q.subs(M, n) * A[n - 1] for n in range(1, 120))}")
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
        log(f"  certificate Pc(M,k) = {Ps}\n  verified: {chk}")
    else:
        log("  no certificate of this shape (degree bound 2m-2)")
    log(f"  time {time.time() - t0:.1f}s")
    out.close()
