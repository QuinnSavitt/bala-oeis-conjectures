"""General arithmetic analyzer for the A357559 pipeline.  Usage: python a357559_arith_general.py m
Reads D,P,Q from data/a357559_pipeline_m{m}.txt (or recomputes for m<=5 from known data is NOT done: run the pipeline first).
Computes: B = P' A_M + Q' A_{M-1} with (P,Q) = M^a (M+1)^b (P',Q') stripped of the common factor, the chain identities
(I1) M^2 B = (M+1)^2 C and (Ij) M^2 (M+2)...(M+j-1) B = (M+j) X_j  [checked symbolically],
the sharp constant c with M^a' (M+1)^b' | c S_m (a',b' from the exponent profile), T | c B, and residue-class facts."""
import sys, re
import sympy as sp
from math import comb, gcd
from sympy import factorint
m = int(sys.argv[1])
M = sp.symbols('M')
txt = open(f"data/a357559_pipeline_m{m}.txt").read()
D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
rec = lambda n: 11*n**2 + 11*n + 3
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(mm, n): return sum((-1)**(n+j)*j**mm*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
# strip common factor M^a (M+1)^b
g = sp.gcd(sp.Poly(P, M), sp.Poly(Q, M)).as_expr()
print(f"m={m}: D = {sp.factor(D)};  gcd(P,Q) = {sp.factor(g)}")
Pp, Qp = sp.cancel(P/g), sp.cancel(Q/g)
print(f"  P' = {sp.expand(Pp)}\n  Q' = {sp.expand(Qp)}")
# chain: express B in terms of A_{M+j}, A_{M+j-1}
def shifted(j):
    aj, ajm1 = sp.symbols(f'a{j} a{j-1}')
    cur, prev = aj, ajm1
    for t in range(j-1, -1, -1):
        n = M + t
        new = ((n+1)**2*cur - rec(n)*prev)/n**2
        cur, prev = prev, new
    return cur, prev, aj, ajm1
chain = {}
for j in range(1, m+1):
    A0, Am1, aj, ajm1 = shifted(j)
    num, den = sp.fraction(sp.together(Pp*A0 + Qp*Am1))
    Pn = sp.Poly(sp.expand(num), aj, ajm1)
    coefs = dict(zip(Pn.monoms(), Pn.coeffs()))
    ca, cb = sp.factor(coefs.get((1, 0), 0)), sp.factor(coefs.get((0, 1), 0))
    gg = sp.factor(sp.gcd(sp.Poly(ca, M), sp.Poly(cb, M)).as_expr())
    print(f"  j={j}: denominator {sp.factor(den)};  gcd of the two coefficients: {gg}")
    chain[j] = (ca, cb, den)
# exponent profile and sharp constant
N = 260
As = [A(n) for n in range(N+m+2)]
Sv = {n: S(m, n) for n in range(1, N)}
def vp(x, p):
    v = 0
    while x and x % p == 0: x //= p; v += 1
    return v
best = {}
for p in (2, 3, 5, 7, 11, 13):
    dM = min(vp(Sv[n], p) - 3*vp(n, p) for n in range(1, N) if n % p == 0)
    dM1 = min(vp(Sv[n], p) - 4*vp(n+1, p) for n in range(1, N) if (n+1) % p == 0)
    best[p] = (dM, dM1)
print("  deficits (v_p(S)-3v_p(M), v_p(S)-4v_p(M+1)) per prime:", best)
a_, b_ = (3, 3) if m % 2 == 0 else (2, 4)
c = 1
for n in range(1, N):
    t = n**a_*(n+1)**b_; need = t // gcd(t, Sv[n]); c = c*need//gcd(c, need)
print(f"  sharp c for M^{a_}(M+1)^{b_} | c S_{m} (M<{N}): {c} = {factorint(c)}")
ce = 1
for n in range(2, N, 2):
    t = n**a_*(n+1)**b_; need = t // gcd(t, Sv[n]); ce = ce*need//gcd(ce, need)
print(f"  even M: sharp c = {ce} = {factorint(ce)};  Bala's C_m = {sp.prod([p for p in sp.primerange(3, m+1)])}")
