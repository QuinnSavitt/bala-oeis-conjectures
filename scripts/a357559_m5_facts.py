"""m=5 facts finder. Identities: (I1) M^2 B5 = (M+1)^2 C5; (Ij) M^2 (M+2)...(M+j-1) B5 = (M+j) X_j, j=2..5,
X_j = (M+j) u_j A_{M+j} - w_j A_{M+j-1}. Verify symbolically; then for p in {2,3,5}, e<=3, find residue classes r mod p^e
such that p^e | X_j(M) for all M = r mod p^e (M<=400). Also: T = 5(M+1)^2(M+2)(M+3)(M+4)(M+5) | 120 B5; even M: T | 60 B5?"""
import sympy as sp
from math import comb
M = sp.symbols('M')
rec = lambda n: 11*n**2 + 11*n + 3
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
P5 = 55*M**5+160*M**4+260*M**3+125*M**2+3*M-12; Q5 = 5*M**5+10*M**4+15*M**3+M-4
u1 = Q5; w1 = 5*M**4+20*M**3+25*M**2-17*M-12
u2 = 5*M**6+65*M**5+295*M**4+510*M**3+134*M**2-338*M-152
u3 = 55*M**7+830*M**6+4725*M**5+12350*M**4+13242*M**3-538*M**2-9478*M-3528
u4 = 610*M**8+11035*M**7+80185*M**6+296040*M**5+564771*M**4+444485*M**3-121760*M**2-361080*M-120096
u5 = 6765*M**9+149440*M**8+1380655*M**7+6864695*M**6+19519583*M**5+30274235*M**4+18647495*M**3-9439040*M**2-17556968*M-5401440
a = sp.symbols('a0:8')  # a[i] = A_{M-1+i}
B5 = P5*a[1] + Q5*a[0]
C5 = u1*a[2] - w1*a[1]
X2 = u2*a[2] - (M+2)*w1*a[3]
X3 = (M+3)*u2*a[4] - u3*a[3]
X4 = u4*a[4] - (M+4)*u3*a[5]
X5 = (M+5)*u4*a[6] - u5*a[5]
def holds(expr):
    e = sp.expand(expr)
    for i in range(0, 5):
        e = sp.expand(sp.together(e.subs(a[i], ((M+i+1)**2*a[i+2] - rec(M+i)*a[i+1])/(M+i)**2)))
    return sp.simplify(e) == 0
print("(I1):", holds(M**2*B5 - (M+1)**2*C5))
print("(I2):", holds(M**2*B5 - (M+2)*X2))
print("(I3):", holds(M**2*(M+2)*B5 - (M+3)*X3))
print("(I4):", holds(M**2*(M+2)*(M+3)*B5 - (M+4)*X4))
print("(I5):", holds(M**2*(M+2)*(M+3)*(M+4)*B5 - (M+5)*X5))
print("P5+2Q5 =", sp.factor(P5+2*Q5), "; Q5-2w1 =", sp.factor(Q5-2*w1))
N = 400
As = [A(n) for n in range(N+10)]
ev = lambda e, m: int(e.subs(M, m))
def Bf(m): return ev(P5, m)*As[m] + ev(Q5, m)*As[m-1]
def Cf(m): return ev(u1, m)*As[m+1] - ev(w1, m)*As[m]
Xf = {2: lambda m: ev(u2, m)*As[m+1] - (m+2)*ev(w1, m)*As[m+2],
      3: lambda m: (m+3)*ev(u2, m)*As[m+3] - ev(u3, m)*As[m+2],
      4: lambda m: ev(u4, m)*As[m+3] - (m+4)*ev(u3, m)*As[m+4],
      5: lambda m: (m+5)*ev(u4, m)*As[m+5] - ev(u5, m)*As[m+4]}
vals = {j: [Xf[j](m) for m in range(1, N)] for j in (2, 3, 4, 5)}
Bv = [Bf(m) for m in range(1, N)]; Cv = [Cf(m) for m in range(1, N)]
print("numeric (I1)-(I5), M<N:", all(m*m*Bv[m-1] == (m+1)**2*Cv[m-1] for m in range(1, N)),
      all(m*m*Bv[m-1] == (m+2)*vals[2][m-1] for m in range(1, N)), all(m*m*(m+2)*Bv[m-1] == (m+3)*vals[3][m-1] for m in range(1, N)),
      all(m*m*(m+2)*(m+3)*Bv[m-1] == (m+4)*vals[4][m-1] for m in range(1, N)), all(m*m*(m+2)*(m+3)*(m+4)*Bv[m-1] == (m+5)*vals[5][m-1] for m in range(1, N)))
print("5|B5:", all(b % 5 == 0 for b in Bv), " 5|C5:", all(c % 5 == 0 for c in Cv), " (M+1)^2|B5:", all(Bv[m-1] % (m+1)**2 == 0 for m in range(1, N)))
T = lambda m: 5*(m+1)**2*(m+2)*(m+3)*(m+4)*(m+5)
print("T | 120 B5:", all((120*Bv[m-1]) % T(m) == 0 for m in range(1, N)), " T | 60 B5:", all((60*Bv[m-1]) % T(m) == 0 for m in range(1, N)),
      " even M: T | 60 B5:", all((60*Bv[m-1]) % T(m) == 0 for m in range(2, N, 2)), " even M: T | 30 B5:", all((30*Bv[m-1]) % T(m) == 0 for m in range(2, N, 2)))
for p in (2, 3, 5):
    for e in (1, 2, 3):
        q = p**e
        for j in (2, 3, 4, 5):
            good = [r for r in range(q) if all(vals[j][m-1] % q == 0 for m in range(1, N) if m % q == r)]
            if good: print(f"  {q} | X_{j}(M) for all M = {good} mod {q}")
        goodB = [r for r in range(q) if all(Bv[m-1] % q == 0 for m in range(1, N) if m % q == r)]
        goodC = [r for r in range(q) if all(Cv[m-1] % q == 0 for m in range(1, N) if m % q == r)]
        print(f"  {q} | B5 for M = {goodB} mod {q};  {q} | C5 for M = {goodC} mod {q}")
print("16 | X_4 for M = 4 mod 8:", all(vals[4][m-1] % 16 == 0 for m in range(1, N) if m % 8 == 4))
print("2 | B5 always:", all(b % 2 == 0 for b in Bv), " A_n odd for n<N:", all(x % 2 == 1 for x in As[:N]))
print("even M: M^2(M+1)^4 | 60 S5:", all((60*S(5, m)) % (m**2*(m+1)**4) == 0 for m in range(2, 160, 2)))
print("P5+Q5 mod 2 =", sp.Poly(sp.expand(P5+Q5), M).as_expr(), " factor:", sp.factor(P5+Q5))
