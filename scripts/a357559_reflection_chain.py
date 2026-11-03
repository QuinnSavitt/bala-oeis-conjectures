"""Test of the reflection explanation of the chain structure (2026-10-27).
Relation: D_m S_m(M) = P_m A_M + Q_m A_{M-1}, P_m = M^a (M+1)^b0 Pt, Q_m = M^a (M+1)^b0 Qt.
(1) Chain divisibility (M+j) | cofactors of X_j  <=>  Pt(-j) A_{j-1} = Qt(-j) A_j  (2 <= j <= m)   [claim]
(2) Reflected relation for T_m(M) = sum_k k^m C(M,k)^2 C(M+k,k):  D_m(-1-M) T_m(M) = P_m(-1-M) A_M - Q_m(-1-M) A_{M+1}
(3) The recurrence-compatible extension A_{-1-n} = eps (-1)^n A_n (both signs) -- check the recurrence for all n in [-30, 30].
Usage: python a357559_reflection_chain.py m1 m2 ..."""
import sys, re
from math import comb
import sympy as sp

M = sp.symbols('M')
rec = lambda n: 11*n**2 + 11*n + 3


def A(n): return sum((-1)**(n+j)*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
def T(m, n): return sum(j**m*comb(n, j)**2*comb(n+j, j) for j in range(n+1))


As = [A(n) for n in range(80)]


def Aext(n, eps):
    return As[n] if n >= 0 else eps*(-1)**(-1-n)*As[-1-n]


for eps in (1, -1):
    ok = all((n+1)**2*Aext(n+1, eps) == rec(n)*Aext(n, eps) + n**2*Aext(n-1, eps) for n in range(-30, 30))
    print(f"(3) extension A_(-1-n) = {eps}*(-1)^n A_n satisfies the recurrence for -30<=n<30: {ok}")
ok_naive = all((n+1)**2*(As[n+1] if n+1 >= 0 else As[-2-n]) == rec(n)*(As[n] if n >= 0 else As[-1-n]) + n**2*(As[n-1] if n-1 >= 0 else As[-n]) for n in range(-30, 30))
print(f"    naive extension A_(-1-n) = A_n satisfies it: {ok_naive}")

for m in map(int, sys.argv[1:]):
    txt = open(f"data/a357559_pipeline_m{m}.txt").read()
    D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
    g = sp.gcd(sp.Poly(P, M), sp.Poly(Q, M)).as_expr(); Pt, Qt = sp.expand(sp.cancel(P/g)), sp.expand(sp.cancel(Q/g))
    ev = lambda e, n: int(e.subs(M, n))
    c1 = all(ev(Pt, -j)*As[j-1] == ev(Qt, -j)*As[j] for j in range(2, m+1))
    c1b = [j for j in range(0, m+3) if ev(Pt, -j)*As[j-1 if j >= 1 else 0]*(1 if j >= 1 else 0) == ev(Qt, -j)*As[j]] if False else None
    # (1') values at j=1 and j=m+1, m+2 for comparison (should generally fail)
    extra = {j: (ev(Pt, -j)*As[j-1] - ev(Qt, -j)*As[j]) == 0 for j in (1, m+1, m+2)}
    c2 = all(ev(D, -1-n)*T(m, n) == ev(P, -1-n)*As[n] - ev(Q, -1-n)*As[n+1] for n in range(0, 40))
    print(f"m={m}: (1) Pt(-j) A_(j-1) = Qt(-j) A_j for 2<=j<={m}: {c1};  at j=1,{m+1},{m+2}: {extra}")
    print(f"      (2) reflected relation D(-1-M) T_m(M) = P(-1-M) A_M - Q(-1-M) A_(M+1) for M<40: {c2}")
    # (4) what the original relation says at M = -j with the twisted extension: D(-j) S_m(-j) ?= P(-j) A_{-j} + Q(-j) A_{-j-1}; D(-j)=0 so RHS must vanish
    rhs = [ev(P, -j)*Aext(-j, 1) + ev(Q, -j)*Aext(-j-1, 1) for j in range(2, m+1)]
    print(f"      (4) P(-j) A_(-j) + Q(-j) A_(-j-1) with the twisted extension, j=2..{m}: {rhs}")
