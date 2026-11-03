"""Faster contiguity pipeline for S_m(M) (A357559 family); same output format as a357559_pipeline.py.
Stage 1: find D(M) S_m = P(M) A_M + Q(M) A_{M-1} by exact Fraction Gaussian elimination (no sympy matrices).
Stage 2: certificate g/F = k^3 Pc(M,k)/(M+k)^2 by solving the linear system with sympy DomainMatrix over QQ.
Usage: python a357559_pipeline_fast.py m1 m2 ...   (writes data/a357559_pipeline_m{m}.txt)"""
import sys, time
from fractions import Fraction as Fr
from math import comb, lcm, gcd
import sympy as sp
from sympy.polys.matrices import DomainMatrix

M, k = sp.symbols('M k')
LOG = "data/a357559_pipeline_m{}.txt"


def S(m, n):
    return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))


A = [S(0, n) for n in range(200)]


def nullspace(rows, ncols):
    """Exact RREF over Fractions; returns a basis of the nullspace (list of vectors)."""
    R = [list(map(Fr, r)) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        inv = 1 / R[r][c]
        R[r] = [x * inv for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [a - f * b for a, b in zip(R[i], R[r])]
        piv.append(c)
        r += 1
        if r == len(R):
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fcol in free:
        v = [Fr(0)] * ncols
        v[fcol] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -R[i][fcol]
        basis.append(v)
    return basis


def fit(m, d):
    rows = 3 * (d + 1) + 10
    mat = []
    for n in range(1, 1 + rows):
        s = S(m, n)
        mat.append([s * n ** j for j in range(d + 1)] + [-A[n] * n ** j for j in range(d + 1)] + [-A[n - 1] * n ** j for j in range(d + 1)])
    ns = nullspace(mat, 3 * (d + 1))
    if len(ns) != 1:
        return None
    v = ns[0]
    den = 1
    for x in v:
        den = lcm(den, x.denominator)
    iv = [int(x * den) for x in v]
    g = 0
    for x in iv:
        g = gcd(g, x)
    iv = [x // g for x in iv]
    D = sum(iv[j] * M ** j for j in range(d + 1))
    P = sum(iv[d + 1 + j] * M ** j for j in range(d + 1))
    Q = sum(iv[2 * (d + 1) + j] * M ** j for j in range(d + 1))
    gg = sp.gcd(sp.gcd(sp.Poly(D, M), sp.Poly(P, M)), sp.Poly(Q, M)).as_expr()
    D, P, Q = [sp.expand(sp.cancel(e / gg)) for e in (D, P, Q)]
    if sp.Poly(D, M).LC() < 0:
        D, P, Q = -D, -P, -Q
    return d, D, P, Q


prev = M * (k - M) / (M + k) ** 2
nxt = -(M - k) * (M + k + 1) ** 2 / (k + 1) ** 3

for m in map(int, sys.argv[1:]):
    t0 = time.time()
    out = open(LOG.format(m), "w")

    def log(s):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    res = None
    for d in range(1, 2 * m + 4):
        res = fit(m, d)
        if res:
            break
    d, D, P, Q = res
    log(f"m={m}: degree {d}\n  D = {sp.factor(D)}\n  P = {sp.factor(P)}\n  Q = {sp.factor(Q)}")
    log(f"  exact for M<150: {all(D.subs(M, n) * S(m, n) == P.subs(M, n) * A[n] + Q.subs(M, n) * A[n - 1] for n in range(1, 150))}")
    log(f"  stage 1 time {time.time() - t0:.1f}s")
    # stage 2: certificate
    r = sp.together(D * k ** m - P - Q * prev)
    deg = 2 * m - 2
    cs = []
    Pk = 0
    for i in range(deg + 1):
        for j in range(deg + 1 - i):
            c = sp.Symbol(f'c_{i}_{j}')
            cs.append(c)
            Pk += c * M ** i * k ** j
    R = k ** 3 * Pk / (M + k) ** 2
    num = sp.expand(sp.numer(sp.together(R.subs(k, k + 1) * nxt - R - r)))
    eqs = sp.Poly(num, M, k).coeffs()
    Amat, bvec = sp.linear_eq_to_matrix(eqs, cs)
    dm = DomainMatrix.from_Matrix(Amat).convert_to(sp.QQ)
    db = DomainMatrix.from_Matrix(bvec).convert_to(sp.QQ)
    aug = dm.hstack(db).rref()[0].to_Matrix()
    ncols = len(cs)
    sol = {c: 0 for c in cs}
    consistent = True
    for row in range(aug.rows):
        nz = [j for j in range(ncols) if aug[row, j] != 0]
        if not nz:
            if aug[row, ncols] != 0:
                consistent = False
            continue
        sol[cs[nz[0]]] = aug[row, ncols]  # free variables set to 0
    if consistent:
        Ps = sp.expand(Pk.subs(sol))
        chk = sp.simplify(sp.together((k ** 3 * Ps / (M + k) ** 2).subs(k, k + 1) * nxt - k ** 3 * Ps / (M + k) ** 2 - r)) == 0
        log(f"  certificate Pc(M,k) = {Ps}\n  verified: {chk}")
    else:
        log(f"  no certificate of this shape (degree bound {deg})")
    log(f"  time {time.time() - t0:.1f}s")
    out.close()
