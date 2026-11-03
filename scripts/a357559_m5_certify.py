"""Certify the m=5 proof: M^2 (M+1)^4 | 120 S_5(M) for all M>=1, and M^2 (M+1)^4 | 60 S_5(M) for even M (=> Bala's conjecture 3 at m=5: n^2 (2n+1)^4 | 15 S_5(2n)).
Relation (contig5, Lean-verified): 5(M+2)(M+3)(M+4)(M+5) S_5 = M^2 (M+1)^2 B,  B = P A_M + Q A_{M-1}.
Identities: (I1) M^2 B = (M+1)^2 C; (Ij) M^2 (M+2)...(M+j-1) B = (M+j) X_j, X_j = alpha_j A_{M+j} + beta_j A_{M+j-1}, j=2..5.
Target: T = 5 (M+1)^2 (M+2)(M+3)(M+4)(M+5) | 120 B  (and | 60 B for even M)."""
import sympy as sp
from math import comb
M = sp.symbols('M')
rec = lambda n: 11*n**2 + 11*n + 3
P = 55*M**5+160*M**4+260*M**3+125*M**2+3*M-12; Q = 5*M**5+10*M**4+15*M**3+M-4
w1 = 5*M**4+20*M**3+25*M**2-17*M-12
u2 = 5*M**6+65*M**5+295*M**4+510*M**3+134*M**2-338*M-152
u3 = 55*M**7+830*M**6+4725*M**5+12350*M**4+13242*M**3-538*M**2-9478*M-3528
u4 = 610*M**8+11035*M**7+80185*M**6+296040*M**5+564771*M**4+444485*M**3-121760*M**2-361080*M-120096
u5 = 6765*M**9+149440*M**8+1380655*M**7+6864695*M**6+19519583*M**5+30274235*M**4+18647495*M**3-9439040*M**2-17556968*M-5401440
alpha = {2: -(M+2)*w1, 3: (M+3)*u2, 4: -(M+4)*u3, 5: (M+5)*u4}
beta = {2: u2, 3: -u3, 4: u4, 5: -u5}
a = sp.symbols('a0:8')  # a[i] = A_{M-1+i}
B = P*a[1] + Q*a[0]; C = Q*a[2] - w1*a[1]
X = {j: alpha[j]*a[j+1] + beta[j]*a[j] for j in (2, 3, 4, 5)}
def holds(expr):
    e = sp.expand(expr)
    for i in range(0, 5):
        e = sp.expand(sp.together(e.subs(a[i], ((M+i+1)**2*a[i+2] - rec(M+i)*a[i+1])/(M+i)**2)))
    return sp.simplify(e) == 0
print("(I1):", holds(M**2*B - (M+1)**2*C))
for j in (2, 3, 4, 5):
    lhs = M**2*B
    for i in range(2, j): lhs = lhs*(M+i)
    print(f"(I{j}):", holds(lhs - (M+j)*X[j]))
# Polynomial facts (checked on residue classes; polynomial residues mod q depend only on M mod q)
def res(e, r, q): return int(e.subs(M, r)) % q
print("P+2Q = 5*(..):", sp.factor(P+2*Q))                                     # => 5 | B via A_{M-1} = 2 A_M mod 5
print("5 | alpha5, beta5 for all M mod 5:", all(res(alpha[5], r, 5) == 0 and res(beta[5], r, 5) == 0 for r in range(5)))
print("25 | alpha5 + 2 beta5 for all M mod 25:", all(res(alpha[5] + 2*beta[5], r, 25) == 0 for r in range(25)))   # => 25 | X5 via A_{M+4} = 2 A_{M+5} mod 5
print("3 | alpha_j, beta_j (j=3,4,5) for all M mod 3:", all(res(alpha[j], r, 3) == 0 and res(beta[j], r, 3) == 0 for j in (3, 4, 5) for r in range(3)))
print("4 | alpha2, beta2 for even M:", all(res(alpha[2], r, 4) == 0 and res(beta[2], r, 4) == 0 for r in (0, 2)))
print("16 | alpha4, beta4 for M = 4 mod 8:", all(res(alpha[4], r, 16) == 0 and res(beta[4], r, 16) == 0 for r in (4, 12)))
print("8 | alpha5, beta5 for M = 3 mod 8:", all(res(alpha[5], r, 8) == 0 and res(beta[5], r, 8) == 0 for r in (3, 11)))
print("2 | P, Q for even M:", all(res(P, r, 2) == 0 and res(Q, r, 2) == 0 for r in (0,)))
# numerics
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 300; As = [A(n) for n in range(N+8)]
ev = lambda e, m: int(e.subs(M, m))
Bf = lambda m: ev(P, m)*As[m] + ev(Q, m)*As[m-1]
Xf = {j: (lambda m, j=j: ev(alpha[j], m)*As[m+j] + ev(beta[j], m)*As[m+j-1]) for j in (2, 3, 4, 5)}
T = lambda m: 5*(m+1)**2*(m+2)*(m+3)*(m+4)*(m+5)
rng = range(1, N)
checks = {
 "relation (M<100)": all(5*(m+2)*(m+3)*(m+4)*(m+5)*S(5, m) == m**2*(m+1)**2*Bf(m) for m in range(1, 100)),
 "(I1)-(I5) numeric": all(m*m*Bf(m) == (m+1)**2*(ev(Q, m)*As[m+1] - ev(w1, m)*As[m]) for m in rng) and all(m*m*Bf(m) == (m+2)*Xf[2](m) for m in rng)
    and all(m*m*(m+2)*Bf(m) == (m+3)*Xf[3](m) for m in rng) and all(m*m*(m+2)*(m+3)*Bf(m) == (m+4)*Xf[4](m) for m in rng) and all(m*m*(m+2)*(m+3)*(m+4)*Bf(m) == (m+5)*Xf[5](m) for m in rng),
 "5 | B": all(Bf(m) % 5 == 0 for m in rng), "25 | X5": all(Xf[5](m) % 25 == 0 for m in rng),
 "3 | X3, X4, X5": all(Xf[j](m) % 3 == 0 for j in (3, 4, 5) for m in rng),
 "4 | X2 (M even)": all(Xf[2](m) % 4 == 0 for m in rng if m % 2 == 0), "16 | X4 (M=4 mod 8)": all(Xf[4](m) % 16 == 0 for m in rng if m % 8 == 4),
 "8 | X5 (M=3 mod 8)": all(Xf[5](m) % 8 == 0 for m in rng if m % 8 == 3), "2 | B (M even)": all(Bf(m) % 2 == 0 for m in rng if m % 2 == 0),
 "T | 120 B": all((120*Bf(m)) % T(m) == 0 for m in rng), "T | 60 B (M even)": all((60*Bf(m)) % T(m) == 0 for m in rng if m % 2 == 0),
 "M^2(M+1)^4 | 120 S5 (M<120)": all((120*S(5, m)) % (m**2*(m+1)**4) == 0 for m in range(1, 120)),
 "Bala conj 3, m=5: n^2(2n+1)^4 | 15 S5(2n) (n<60)": all((15*S(5, 2*n)) % (n**2*(2*n+1)**4) == 0 for n in range(1, 60)),
 "sharp: 60 S5 fails for some odd M": any((60*S(5, m)) % (m**2*(m+1)**4) != 0 for m in range(1, 60)),
 "sharp: 40 S5 fails": any((40*S(5, m)) % (m**2*(m+1)**4) != 0 for m in range(1, 60)), "sharp: 24 S5 fails": any((24*S(5, m)) % (m**2*(m+1)**4) != 0 for m in range(1, 60)),
 "sharp even M: 30 S5 fails": any((30*S(5, m)) % (m**2*(m+1)**4) != 0 for m in range(2, 120, 2)),
}
for n_, ok in checks.items(): print(f"{n_}: {ok}")
