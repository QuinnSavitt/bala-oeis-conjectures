"""Arithmetic structure for m=5: 5(M+2)(M+3)(M+4)(M+5) S_5 = M^2 (M+1)^2 B5,
B5 = P5 A_M + Q5 A_{M-1}, P5 = 55M^5+160M^4+260M^3+125M^2+3M-12, Q5 = 5M^5+10M^4+15M^3+M-4.
Target: M^2 (M+1)^4 | c S_5(M)  <=>  T = 5 (M+1)^2 (M+2)(M+3)(M+4)(M+5) | c B5.
Find the sharp c, the shifted identities M^2 (M+2)...(M+j-1) B5 = (M+j) X_j  (j=2..5) and M^2 B5 = (M+1)^2 C5, and the small-prime facts."""
import sympy as sp
from math import comb, gcd
from sympy import factorint
M = sp.symbols('M')
rec = lambda n: 11*n**2 + 11*n + 3
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 300
As = [A(n) for n in range(N+10)]
P5 = 55*M**5+160*M**4+260*M**3+125*M**2+3*M-12; Q5 = 5*M**5+10*M**4+15*M**3+M-4
ev = lambda e, m: int(e.subs(M, m))
B5 = lambda m: ev(P5, m)*As[m] + ev(Q5, m)*As[m-1]
print("relation exact:", all(5*(m+2)*(m+3)*(m+4)*(m+5)*S(5, m) == m**2*(m+1)**2*B5(m) for m in range(1, 80)))
# sharp constant for M^2 (M+1)^4 | c S5
c = 1
for m in range(1, 200):
    t = m**2*(m+1)**4; s = S(5, m)
    g = gcd(t, s); need = t // g
    c = c*need // gcd(c, need)
print("sharp c for M^2(M+1)^4 | c S5 (M<200):", c, factorint(c))
# also check M^3 and (M+1)^5 variants
for (a, b) in ((3, 4), (2, 5)):
    c2 = 1
    for m in range(1, 120):
        t = m**a*(m+1)**b; s = S(5, m); g = gcd(t, s); need = t // g; c2 = c2*need // gcd(c2, need)
        if c2 > 10**6: break
    print(f"M^{a}(M+1)^{b}: c =", c2 if c2 <= 10**6 else "huge")
# shifted identities
def shifted(j):
    aj, ajm1 = sp.symbols(f'a{j} a{j-1}')
    cur, prev = aj, ajm1
    for t in range(j - 1, -1, -1):
        n = M + t
        new = ((n+1)**2*cur - rec(n)*prev) / n**2
        cur, prev = prev, new
    return cur, prev, aj, ajm1
for j in (1, 2, 3, 4, 5):
    A0, Am1, aj, ajm1 = shifted(j)
    B = sp.together(P5*A0 + Q5*Am1)
    num, den = sp.fraction(B)
    num = sp.expand(num); den = sp.factor(den)
    Pn = sp.Poly(num, aj, ajm1)
    print(f"j={j}: B5 = [ ... ] / ({den})")
    for mon, coef in zip(Pn.monoms(), Pn.coeffs()):
        print(f"   coeff a_(M+{j})^{mon[0]} a_(M+{j-1})^{mon[1]}:", sp.factor(coef))
# which (M+j)^e | c*B5 and (M+1)^e | B5?
for e in (1, 2, 3):
    print(f"(M+1)^{e} | B5:", all(B5(m) % (m+1)**e == 0 for m in range(1, N)))
for cc in (1, 2, 3, 4, 5, 6, 8, 12, 24, 30, 40, 60, 120, 240):
    print(f"c={cc}:", {f"(M+{j})|cB5": all((cc*B5(m)) % (m+j) == 0 for m in range(1, N)) for j in (2, 3, 4, 5)},
          " 5|B5:", all(B5(m) % 5 == 0 for m in range(1, N)),
          " T|cB5:", all((cc*B5(m)) % (5*(m+1)**2*(m+2)*(m+3)*(m+4)*(m+5)) == 0 for m in range(1, N)))
print("Bala conj3 m=5: n^2 (2n+1)^4 | 15 S5(2n):", all((15*S(5, 2*n)) % (n**2*(2*n+1)**4) == 0 for n in range(1, 60)))
