"""Arithmetic structure for m=4: 5(M+2)(M+3)(M+4) S_4 = M^3 (M+1) B4,
B4 = (34M^3+74M^2+70M+21) A_M + 3(M^3+M^2-1) A_{M-1}.  Target: M^3 (M+1)^3 | 24 S_4(M) (profile: 2-deficit 3, 3-deficit 1).
Compute: C4 with M^2 B4 = (M+1)^2 C4?; shifted identities prod_{i<j}(M+i)^2 * X = (M+j) W_j; numerics of all small-prime facts."""
import sympy as sp
from math import comb, gcd
M = sp.symbols('M')
rec = lambda n: 11*n**2 + 11*n + 3
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 200
As = [A(n) for n in range(N+8)]
P4 = 34*M**3+74*M**2+70*M+21; Q4 = 3*(M**3+M**2-1)
B4 = lambda m: int(P4.subs(M, m))*As[m] + int(Q4.subs(M, m))*As[m-1]
print("relation exact:", all(5*(m+2)*(m+3)*(m+4)*S(4, m) == m**3*(m+1)*B4(m) for m in range(1, 60)))
# express A_M, A_{M-1} via a_j = A_{M+j}, a_{j-1}: climb with the recurrence
def shifted(j):
    aj, ajm1 = sp.symbols(f'a{j} a{j-1}')
    cur, prev = aj, ajm1          # A_{M+j}, A_{M+j-1}
    for t in range(j - 1, -1, -1):   # compute A_{M+t-1} from A_{M+t+1}=cur, A_{M+t}=prev using rec at n = M+t
        n = M + t
        new = ((n+1)**2*cur - rec(n)*prev) / n**2
        cur, prev = prev, new
    return cur, prev, aj, ajm1       # A_M, A_{M-1}
for j in (1, 2, 3, 4):
    A0, Am1, aj, ajm1 = shifted(j)
    B = sp.together(P4*A0 + Q4*Am1)
    num, den = sp.fraction(B)
    num = sp.expand(num); den = sp.factor(den)
    Pn = sp.Poly(num, aj, ajm1)
    print(f"j={j}: denominator {den}")
    for mon, coef in zip(Pn.monoms(), Pn.coeffs()):
        print(f"   coeff a_(M+{j})^{mon[0]} a_(M+{j-1})^{mon[1]}:", sp.factor(coef))
# numerics: which (M+j) | c*B4, and (M+1)^2 | B4?
for c in (1, 2, 3, 4, 6, 8, 12, 24):
    print(f"c={c}:", {f"(M+{j})|c B4": all((c*B4(m)) % (m+j) == 0 for m in range(1, N)) for j in (2, 3, 4)},
          " (M+1)^2|cB4:", all((c*B4(m)) % (m+1)**2 == 0 for m in range(1, N)), " 5|B4:", all(B4(m) % 5 == 0 for m in range(1, N)))
print("target M^3(M+1)^3 | 24 S4:", all((24*S(4, m)) % (m**3*(m+1)**3) == 0 for m in range(1, 80)))
print("M^3 | 24 S4 and (M+1)^3 | 6 S4?", all((24*S(4, m)) % m**3 == 0 for m in range(1, 80)), all((6*S(4, m)) % (m+1)**3 == 0 for m in range(1, 80)))
print("(M+1)^3 | 2 S4?", all((2*S(4, m)) % (m+1)**3 == 0 for m in range(1, 80)), " (M+1)^3 | 3 S4?", all((3*S(4, m)) % (m+1)**3 == 0 for m in range(1, 80)))
print("Bala conj2 m=4: n^3 (2n+1)^2 | 3 S4(2n):", all((3*S(4, 2*n)) % (n**3*(2*n+1)**2) == 0 for n in range(1, 40)))
