"""Exact polynomial identities for the m=3 proof (A357559 conjecture 4), derived from the Apery recurrence
(n+1)^2 A_{n+1} = rec(n) A_n + n^2 A_{n-1}, rec(n) = 11n^2+11n+3, treating A_{M+1}, A_{M+2} (or A_{M+2}, A_{M+3}) as free symbols.
B3 = 3(7M^2+5M+1) A_M + (2M^2+1) A_{M-1};  C3 = (2M^2+1) A_{M+1} - (M^2+5M+3) A_M."""
import sympy as sp
from math import comb
M, a1, a2, a3 = sp.symbols('M a1 a2 a3')   # a1 = A_{M+1}, a2 = A_{M+2}, a3 = A_{M+3}
rec = lambda n: 11*n**2 + 11*n + 3
# --- in terms of a1, a2 ---
A0 = ((M+2)**2*a2 - rec(M+1)*a1) / (M+1)**2           # from recurrence at n = M+1
Am1 = ((M+1)**2*a1 - rec(M)*A0) / M**2                # at n = M
B3 = sp.together(3*(7*M**2+5*M+1)*A0 + (2*M**2+1)*Am1)
C3 = sp.together((2*M**2+1)*a1 - (M**2+5*M+3)*A0)
def show(name, expr, mult):
    e = sp.expand(sp.together(expr*mult))
    assert sp.denom(sp.together(e)) == 1, (name, sp.together(e))
    P = sp.Poly(e, a1, a2, a3)
    print(name, "* ", mult, " = ")
    for mon, coef in zip(P.monoms(), P.coeffs()):
        print("     ", mon, ":", sp.factor(coef))
show("C3", C3, (M+1)**2)          # expect (M+2) factor in the a1 coefficient as well
show("B3", B3, M**2*(M+1)**2)     # expect (M+2) factor overall
# --- in terms of a2, a3 (for the (M+3) statements) ---
A1 = ((M+3)**2*a3 - rec(M+2)*a2) / (M+2)**2
A0b = ((M+2)**2*a2 - rec(M+1)*A1) / (M+1)**2
Am1b = ((M+1)**2*A1 - rec(M)*A0b) / M**2
B3b = sp.together(3*(7*M**2+5*M+1)*A0b + (2*M**2+1)*Am1b)
C3b = sp.together((2*M**2+1)*A1 - (M**2+5*M+3)*A0b)
show("C3 (a2,a3)", C3b, (M+1)**2*(M+2)**2)
show("B3 (a2,a3)", B3b, M**2*(M+2)**2)
# the coefficient identity for Lemma L3: 3M^2(7M^2+5M+1) - (2M^2+1) rec(M) = -(M+1)^2 (M^2+5M+3)
print("L3 coefficient:", sp.factor(3*M**2*(7*M**2+5*M+1) - (2*M**2+1)*rec(M)))
# numeric check of all displayed identities
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
As = [A(n) for n in range(80)]
ok = True
for m in range(1, 70):
    sub = {M: m, a1: As[m+1], a2: As[m+2], a3: As[m+3]}
    B3n = 3*(7*m*m+5*m+1)*As[m] + (2*m*m+1)*As[m-1]
    C3n = (2*m*m+1)*As[m+1] - (m*m+5*m+3)*As[m]
    ok &= (sp.expand(C3*(M+1)**2).subs(sub) == C3n*(m+1)**2)
    ok &= (sp.expand(B3*M**2*(M+1)**2).subs(sub) == B3n*m*m*(m+1)**2)
    ok &= (sp.expand(C3b*(M+1)**2*(M+2)**2).subs(sub) == C3n*(m+1)**2*(m+2)**2)
    ok &= (sp.expand(B3b*M**2*(M+2)**2).subs(sub) == B3n*m*m*(m+2)**2)
print("all identities numerically exact for M<70:", ok)
