"""Independent symbolic check of the Gosper certificate in data/a357559_pipeline_m{m}.txt.
Identity (cleared of denominators):
   R(M,k+1)*N(M,k) - R(M,k) = D k^m - P - Q*Pr(M,k),
   R = k^3 Pc(M,k)/(M+k)^2, N = -(M-k)(M+k+1)^2/(k+1)^3, Pr = M(k-M)/(M+k)^2.
Also check D,P,Q have integer coefficients and Pc too, and recompute S_m relation exactly for M <= 400."""
import re, sys, os
from math import comb
import sympy as sp
REPO = "."   # run from the repository root
M, k = sp.symbols('M k')
for m in [int(a) for a in sys.argv[1:]]:
    txt = open(os.path.join(REPO, "data", f"a357559_pipeline_m{m}.txt")).read()
    D = sp.sympify(re.search(r"D = (.*)", txt).group(1))
    P = sp.sympify(re.search(r"P = (.*)", txt).group(1))
    Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
    Pc = sp.sympify(re.search(r"Pc\(M,k\) = (.*)", txt).group(1))
    # multiply identity by (k+1)^3 (M+k)^2 (M+k+1)^2
    lhs = (k+1)**3 * Pc.subs(k, k+1) * (-(M-k)) * (M+k)**2 - k**3*Pc*(k+1)**3*(M+k+1)**2
    # R(M,k+1)*N = (k+1)^3 Pc(k+1)/(M+k+1)^2 * (-(M-k)(M+k+1)^2/(k+1)^3) = -(M-k) Pc(k+1)
    # times (k+1)^3 (M+k)^2 (M+k+1)^2 / ... careful: recompute directly
    R = lambda kk: kk**3*Pc.subs(k, kk)/(M+kk)**2
    Nx = -(M-k)*(M+k+1)**2/(k+1)**3
    Pr = M*(k-M)/(M+k)**2
    den = (k+1)**3*(M+k)**2*(M+k+1)**2
    L = sp.Poly(sp.expand(sp.cancel((R(k+1)*Nx - R(k))*den)), M, k)
    Rr = sp.Poly(sp.expand(sp.cancel((D*k**m - P - Q*Pr)*den)), M, k)
    ok = (L - Rr).is_zero
    intc = all(c.is_integer for c in sp.Poly(Pc, M, k).coeffs()) and all(c.is_integer for e in (D, P, Q) for c in sp.Poly(e, M).coeffs())
    # exact numeric check of the relation itself, M <= 400 (independent of the certificate)
    Dl, Pl, Ql = [sp.lambdify(M, e, 'math') for e in (D, P, Q)]
    Dp, Pp_, Qp_ = [sp.Poly(e, M) for e in (D, P, Q)]
    def ev(p, n): return int(p.eval(n))
    def A(n): return sum((-1)**(n+j)*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
    def S(n): return sum((-1)**(n+j)*j**m*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
    Aprev = A(0); bad = []
    NMAX = 400
    for n in range(1, NMAX+1):
        An = A(n)
        if ev(Dp, n)*S(n) != ev(Pp_, n)*An + ev(Qp_, n)*Aprev: bad.append(n)
        Aprev = An
    print(f"m={m}: certificate identity symbolic: {ok}; integer coeffs: {intc}; deg Pc={sp.Poly(Pc,M,k).total_degree()}; "
          f"relation exact for 1<=M<={NMAX}: {not bad} {bad[:5]}", flush=True)
