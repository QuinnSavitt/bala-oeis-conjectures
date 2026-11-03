"""Reflection M -> -1-M.  F(-1-M,k) = (-1)^(M+1) C(M,k)^2 C(M+k,k) (finite sum), so S_m(-1-M) "=" (-1)^(M+1) T_m(M),
T_m(M) = sum_k k^m C(M,k)^2 C(M+k,k)  (moments of the other Apery representation; T_0 = A).
Test: does the contiguity relation D_m(M) S_m(M) = P_m(M) A_M + Q_m(M) A_{M-1}, evaluated at M -> -1-M with A_{-1-n} = A_n,
give D_m(-1-M) T_m(M) = e1 P_m(-1-M) A_M + e2 Q_m(-1-M) A_{M+1} for signs e1, e2?"""
import re, sympy as sp
from math import comb
M = sp.symbols('M')
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def T(m, n): return sum(j**m*comb(n,j)**2*comb(n+j,j) for j in range(n+1))
As = [A(n) for n in range(80)]
print("A_n = sum C(n,k)^2 C(n+k,k)?", all(As[n] == T(0, n) for n in range(40)))
rels = {2: ("5*(M+2)", "M**2*(13*M+7)", "M**2*(M-1)"), 3: ("5*(M+2)*(M+3)", "3*M**2*(M+1)*(7*M**2+5*M+1)", "M**2*(M+1)*(2*M**2+1)"),
        4: ("5*(M+2)*(M+3)*(M+4)", "M**3*(M+1)*(34*M**3+74*M**2+70*M+21)", "3*M**3*(M+1)*(M**3+M**2-1)"),
        5: ("5*(M+2)*(M+3)*(M+4)*(M+5)", "M**2*(M+1)**2*(55*M**5+160*M**4+260*M**3+125*M**2+3*M-12)", "M**2*(M+1)**2*(5*M**5+10*M**4+15*M**3+M-4)")}
for m, (D, P, Q) in rels.items():
    D, P, Q = map(sp.sympify, (D, P, Q))
    Dr, Pr, Qr = [sp.expand(e.subs(M, -1-M)) for e in (D, P, Q)]
    found = None
    for e1 in (1, -1):
        for e2 in (1, -1):
            ok = all(int(Dr.subs(M, n))*T(m, n) == e1*int(Pr.subs(M, n))*As[n] + e2*int(Qr.subs(M, n))*As[n+1] for n in range(1, 40))
            if ok: found = (e1, e2)
    print(f"m={m}: reflected relation holds with signs {found};  D(-1-M) = {sp.factor(Dr)};  P(-1-M) = {sp.factor(Pr)};  Q(-1-M) = {sp.factor(Qr)}")
    # divisibility of T_m(M): profile
    import math
    for a, b in ((1,1),(2,1),(1,2),(2,2),(3,2),(2,3),(3,3)):
        c = 1
        for n in range(1, 120):
            t = n**a*(n+1)**b; tm = T(m, n); g = math.gcd(t, tm); need = t//g; c = c*need//math.gcd(c, need)
            if c > 10**7: break
        if c <= 10**7: print(f"   M^{a}(M+1)^{b} | {c} T_{m}(M)  (M<120)", end=";")
    print()
