"""Facts finder for general m (needs data/a357559_pipeline_m{m}.txt).  Builds B, C, X_j from the chain, verifies the identities
symbolically, computes the sharp constant c and T | c B, and lists the residue-class divisibilities of X_j, B, C by 2^e, 3^e, 5^e
(and whether they are coefficient-wise polynomial facts).  Usage: python a357559_facts_general.py m"""
import sys, re, math
import sympy as sp
from math import comb
m = int(sys.argv[1]); M = sp.symbols('M')
txt = open(f"data/a357559_pipeline_m{m}.txt").read()
D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
rec = lambda n: 11*n**2 + 11*n + 3
g = sp.gcd(sp.Poly(P, M), sp.Poly(Q, M)).as_expr(); Pp, Qp = sp.expand(sp.cancel(P/g)), sp.expand(sp.cancel(Q/g))
a_, b_ = (3, 3) if m % 2 == 0 else (2, 4)
def shifted(j):
    aj, ajm1 = sp.symbols(f'a{j} a{j-1}'); cur, prev = aj, ajm1
    for t in range(j-1, -1, -1):
        n = M + t; new = ((n+1)**2*cur - rec(n)*prev)/n**2; cur, prev = prev, new
    return cur, prev, aj, ajm1
coef = {}   # j -> (alpha_j, beta_j): X_j = alpha_j A_{M+j} + beta_j A_{M+j-1}, with M^2 (M+2)...(M+j-1) B = (M+j) X_j  (j>=2), M^2 B = (M+1)^2 C (j=1)
for j in range(1, m+1):
    A0, Am1, aj, ajm1 = shifted(j)
    num, den = sp.fraction(sp.together(Pp*A0 + Qp*Am1)); Pn = sp.Poly(sp.expand(num), aj, ajm1); cs = dict(zip(Pn.monoms(), Pn.coeffs()))
    ca, cb = cs.get((1, 0), 0), cs.get((0, 1), 0)
    # den = M^2 (M+1)^2 ... (M+j-1)^2 ; target cofactor: j=1: (M+1)^2 / den*M^2... we normalise: X_j = (num)/( (M+1)^2 (M+2)...(M+j) ) * sign; check exactness
    if j == 1: f = (M+1)**2
    else: f = (M+1)**2*sp.prod([M+i for i in range(2, j+1)])
    al, be = sp.cancel(ca/f), sp.cancel(cb/f)
    assert al.is_polynomial(M) and be.is_polynomial(M), f"j={j}: cofactor not polynomial"
    coef[j] = (sp.expand(al), sp.expand(be))
print(f"m={m}: chain cofactors polynomial for j=1..{m}: OK  (gcd(P,Q) = {sp.factor(g)}, D = {sp.factor(D)})")
def A(n): return sum((-1)**(n+jj)*comb(n,jj)*comb(n+jj,jj)**2 for jj in range(n+1))
def S(mm, n): return sum((-1)**(n+jj)*jj**mm*comb(n,jj)*comb(n+jj,jj)**2 for jj in range(n+1))
N = 300; As = [A(n) for n in range(N+m+3)]
ev = lambda e, n: int(e.subs(M, n))
Bf = lambda n: ev(Pp, n)*As[n] + ev(Qp, n)*As[n-1]
Xf = {j: (lambda n, j=j: ev(coef[j][0], n)*As[n+j] + ev(coef[j][1], n)*As[n+j-1]) for j in range(1, m+1)}
print("numeric identities:", all(n*n*Bf(n) == (n+1)**2*Xf[1](n) for n in range(1, N)),
      all(n*n*math.prod(n+i for i in range(2, j))*Bf(n) == (n+j)*Xf[j](n) for j in range(2, m+1) for n in range(1, N)))
Tf = lambda n: 5*(n+1)**2*math.prod(n+i for i in range(2, m+1))
c = 1
for n in range(1, N):
    t = Tf(n); b = Bf(n); need = t//math.gcd(t, b); c = c*need//math.gcd(c, need)
ce = 1
for n in range(2, N, 2):
    t = Tf(n); b = Bf(n); need = t//math.gcd(t, b); ce = ce*need//math.gcd(ce, need)
print(f"sharp c with T | c B: {c} = {sp.factorint(c)};  even M: {ce} = {sp.factorint(ce)}")
print(f"=> M^{a_}(M+1)^{b_} | {c} S_{m}(M) (M<120):", all((c*S(m, n)) % (n**a_*(n+1)**b_) == 0 for n in range(1, 120)))
vals = {j: [Xf[j](n) for n in range(1, N)] for j in range(1, m+1)}; Bv = [Bf(n) for n in range(1, N)]
def res(e, r, q): return int(e.subs(M, r)) % q
for p in (2, 3, 5, 7):
    for e in (1, 2, 3, 4):
        q = p**e
        if q > 125: continue
        for j in range(1, m+1):
            good = [r for r in range(q) if all(vals[j][n-1] % q == 0 for n in range(1, N) if n % q == r)]
            if good and good != []:
                polyfact = [r for r in good if res(coef[j][0], r, q) == 0 and res(coef[j][1], r, q) == 0]
                print(f"  {q} | X_{j} for M in {good} mod {q}; coefficient-wise on {polyfact}")
        goodB = [r for r in range(q) if all(Bv[n-1] % q == 0 for n in range(1, N) if n % q == r)]
        if goodB: print(f"  {q} | B for M in {goodB} mod {q}; coefficient-wise on {[r for r in goodB if res(Pp, r, q) == 0 and res(Qp, r, q) == 0]}")
