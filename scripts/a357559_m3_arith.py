"""Arithmetic for the m=3 case (Bala's conjecture 4 and the sharp form M^2 (M+1)^3 | 6 S_3(M)).
Relation: 5(M+2)(M+3) S_3 = M^2 (M+1) B3,  B3 = 3(7M^2+5M+1) A_M + (2M^2+1) A_{M-1}.
Lemma: M^2 B3 = (M+1)^2 C3,  C3 = (2M^2+1) A_{M+1} - (M^2+5M+3) A_M.   Hence 5(M+2)(M+3) S_3 = (M+1)^3 C3.
Use the recurrence to express C3 mod (M+2)^2 and mod (M+3)^2 as polynomial multiples of A_{M+1}, A_{M+2}, A_{M+3}."""
import sympy as sp
from math import comb
M = sp.symbols('M')
a2, a3 = sp.symbols('a2 a3')     # A_{M+2}, A_{M+3}
rec = lambda n: (11*n**2 + 11*n + 3)             # (n+1)^2 A_{n+1} = rec(n) A_n + n^2 A_{n-1}
# A_{M+1} from recurrence at n = M+2: (M+3)^2 A_{M+3} = rec(M+2) A_{M+2} + (M+2)^2 A_{M+1}
A1 = ((M+3)**2 * a3 - rec(M+2) * a2) / (M+2)**2
A0 = ((M+2)**2 * a2 - rec(M+1) * A1) / (M+1)**2
Am1 = ((M+1)**2 * A1 - rec(M) * A0) / M**2
B3 = sp.together(3*(7*M**2+5*M+1)*A0 + (2*M**2+1)*Am1)
C3 = sp.together((2*M**2+1)*A1 - (M**2+5*M+3)*A0)
print("check M^2 B3 - (M+1)^2 C3 =", sp.simplify(M**2*B3 - (M+1)**2*C3))
C3n = sp.factor(sp.numer(C3)); C3d = sp.factor(sp.denom(C3))
print("C3 =", C3n, "/", C3d)
# polynomial in a2, a3
P = sp.Poly(sp.expand(sp.numer(C3)), a2, a3)
for mon, coef in zip(P.monoms(), P.coeffs()):
    print("  coeff of a2^%d a3^%d:" % mon, sp.factor(coef))
# numerics on the facts we need
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m,n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 250
As = [A(n) for n in range(N+5)]
B3f = lambda m: 3*(7*m*m+5*m+1)*As[m] + (2*m*m+1)*As[m-1]
C3f = lambda m: (2*m*m+1)*As[m+1] - (m*m+5*m+3)*As[m]
print("(*) 5(M+2)(M+3)S_3 = (M+1)^3 C3 exact M<70:", all(5*(m+2)*(m+3)*S(3,m) == (m+1)**3*C3f(m) for m in range(1,70)))
for c in (1,2,3,6):
    print(f"(M+2) | {c} C3:", all((c*C3f(m)) % (m+2) == 0 for m in range(1,N)),
          f" (M+3) | {c} C3:", all((c*C3f(m)) % (m+3) == 0 for m in range(1,N)),
          f" (M+2)(M+3) | {c} C3:", all((c*C3f(m)) % ((m+2)*(m+3)) == 0 for m in range(1,N)))
print("5 | C3 when 5 | M+1:", all(C3f(m) % 5 == 0 for m in range(4,N,5)))
print("5 | C3 always?", all(C3f(m) % 5 == 0 for m in range(1,N)))
print("C3 mod 5 pattern by M mod 5:", {r: sorted(set(C3f(m) % 5 for m in range(r if r else 5, N, 5))) for r in range(5)})
print("C3 mod (M+2) for M=1..30:", [C3f(m) % (m+2) for m in range(1,31)])
print("C3 mod (M+3) for M=1..30:", [C3f(m) % (m+3) for m in range(1,31)])
print("(M+1)^3 | 2 S_3:", all((2*S(3,m)) % (m+1)**3 == 0 for m in range(1,80)))
print("M^2 (M+1) | 6 S_3:", all((6*S(3,m)) % (m*m*(m+1)) == 0 for m in range(1,80)))
print("sharp M^2(M+1)^3 | 6 S_3:", all((6*S(3,m)) % (m*m*(m+1)**3) == 0 for m in range(1,80)))
