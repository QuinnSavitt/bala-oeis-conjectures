"""Algebraic inputs of the reflection theorem (2026-10-27), for each m with a pipeline log.
Certificate: R(k+1) nxt(k) - R(k) = r(k), R = k^3 Pc(M,k)/(M+k)^2, nxt = F(M,k+1)/F(M,k), prev = F(M-1,k)/F(M,k),
r = D k^m - P - Q prev.  Checks:
 (i)  certificate identity (symbolic);
 (ii) pole identity M Pc(M,-M) = 2 Q(M) (symbolic) -- forced by multiplying the certificate identity by (M+k)^2 and setting k=-M;
 (iii) the reflected telescoping: for N = 0..25, sum_{k=0}^{N} r(-1-N,k) F(-1-N,k) = (2N+1) Pc(-1-N,N+1) F(-1-N,N) (numeric),
      and the reflected relation D(-1-N) T_m(N) = P(-1-N) A_N - Q(-1-N) A_{N+1};
 (iv) P(-j) A_{j-1} = Q(-j) A_j for 2 <= j <= m (the chain structure), and the cofactor divisibility from it.
Usage: python a357559_reflection_proof.py m1 m2 ..."""
import sys, re
from math import comb
from fractions import Fraction as Fr
import sympy as sp

M, k = sp.symbols('M k')
nxt = -(M - k)*(M + k + 1)**2/(k + 1)**3
prev = M*(k - M)/(M + k)**2


def A(n): return sum((-1)**(n+j)*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
def T(m, n): return sum(j**m*comb(n, j)**2*comb(n+j, j) for j in range(n+1))
def F(Mv, kv):  # F(M,k) for any integer M (generalised binomials), k >= 0
    b1 = Fr(1)
    for i in range(kv): b1 *= Fr(Mv - i, i + 1)
    b2 = Fr(1)
    for i in range(kv): b2 *= Fr(Mv + kv - i, i + 1)
    return (-1)**((Mv + kv) % 2)*b1*b2*b2


As = [A(n) for n in range(60)]
for m in map(int, sys.argv[1:]):
    txt = open(f"data/a357559_pipeline_m{m}.txt").read()
    D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
    Pc = sp.sympify(re.search(r"certificate Pc\(M,k\) = (.*)", txt).group(1))
    R = k**3*Pc/(M + k)**2
    r = D*k**m - P - Q*prev
    i_ok = sp.simplify(sp.together(R.subs(k, k + 1)*nxt - R - r)) == 0
    ii_ok = sp.expand(M*Pc.subs(k, -M) - 2*Q) == 0
    ev = lambda e, **kw: e.subs(kw)
    iii_tel = True; iii_rel = True
    for N in range(0, 26):
        Mv = -1 - N
        lhs = sum(Fr(int(sp.numer(sp.together(r.subs({M: Mv, k: kv})))), int(sp.denom(sp.together(r.subs({M: Mv, k: kv})))))*F(Mv, kv) for kv in range(0, N + 1))
        rhs = (2*N + 1)*Fr(int(Pc.subs({M: Mv, k: N + 1})))*F(Mv, N)
        iii_tel &= (lhs == rhs)
        iii_rel &= (int(D.subs(M, Mv))*T(m, N) == int(P.subs(M, Mv))*As[N] - int(Q.subs(M, Mv))*As[N + 1])
    iv_ok = all(int(P.subs(M, -j))*As[j - 1] == int(Q.subs(M, -j))*As[j] for j in range(2, m + 1))
    print(f"m={m}: (i) certificate {i_ok}; (ii) M Pc(M,-M) = 2Q {ii_ok}; (iii) reflected telescoping N<=25 {iii_tel}, reflected relation {iii_rel}; (iv) P(-j)A_(j-1)=Q(-j)A_j, 2<=j<={m}: {iv_ok}")
