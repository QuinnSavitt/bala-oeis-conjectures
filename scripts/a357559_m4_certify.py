"""Certify the m=4 proof (Bala's conjecture 2, m=4): M^3 (M+1)^3 | 24 S_4(M).
Relation: 5(M+2)(M+3)(M+4) S_4 = M^3 (M+1) B,  B = P A_M + Q A_{M-1}, P = 34M^3+74M^2+70M+21, Q = 3(M^3+M^2-1).
(I1) M^2 B = (M+1)^2 C,       C = Q A_{M+1} + (M^3+6M^2+15M+9) A_M
(I2) M^2 B = (M+2) E,         E = (M+2)(M^3+6M^2+15M+9) A_{M+2} - (8M^4+74M^3+231M^2+282M+114) A_{M+1}
(I3) M^2 (M+2) B = (M+3) G,   G = (89M^5+999M^4+4229M^3+8405M^2+7770M+2646) A_{M+2} - (M+3)(8M^4+74M^3+231M^2+282M+114) A_{M+3}
(I4) M^2 (M+2)(M+3) B = (M+4) K, K = (M+4)(89M^5+...+2646) A_{M+4} - (987M^6+14040M^5+80410M^4+235888M^3+370905M^2+293328M+90072) A_{M+3}
Facts: 5|B, 5|C (via L5); 3|G if 3|M; 3|K if M=2 mod 3; 8|K if M=4 mod 8.  Target T = 5(M+1)^2(M+2)(M+3)(M+4) | 24 B."""
import sympy as sp
from math import comb
M, k = sp.symbols('M k')
rec = lambda n: 11*n**2 + 11*n + 3
P = 34*M**3+74*M**2+70*M+21; Q = 3*(M**3+M**2-1)
c1 = M**3+6*M**2+15*M+9; c2 = 8*M**4+74*M**3+231*M**2+282*M+114
c3 = 89*M**5+999*M**4+4229*M**3+8405*M**2+7770*M+2646; c4 = 987*M**6+14040*M**5+80410*M**4+235888*M**3+370905*M**2+293328*M+90072
# symbolic: (I1)-(I4) as consequences of the recurrence with free symbols
a = sp.symbols('a0:6')   # a[i] = A_{M-1+i}: a0=A_{M-1}, a1=A_M, a2=A_{M+1}, ...
R = [sp.Eq((M+i+1)**2*a[i+2], rec(M+i)*a[i+1] + (M+i)**2*a[i]) for i in range(0, 4)]   # rec at n=M+i, i=0..3
B = P*a[1] + Q*a[0]; C = Q*a[2] + c1*a[1]; E = (M+2)*c1*a[3] - c2*a[2]; G = c3*a[3] - (M+3)*c2*a[4]; K = (M+4)*c3*a[5] - c4*a[4]
def holds(expr):   # expr == 0 modulo the recurrence relations: eliminate a0, then a1, ... using R
    e = sp.expand(expr)
    for i in range(0, 4):   # substitute a[i] from R[i]: a[i] = ((M+i+1)^2 a[i+2] - rec a[i+1]) / (M+i)^2
        e = sp.expand(sp.together(e.subs(a[i], ((M+i+1)**2*a[i+2] - rec(M+i)*a[i+1])/(M+i)**2)))
    return sp.simplify(e) == 0
print("(I1):", holds(M**2*B - (M+1)**2*C)); print("(I2):", holds(M**2*B - (M+2)*E)); print("(I3):", holds(M**2*(M+2)*B - (M+3)*G)); print("(I4):", holds(M**2*(M+2)*(M+3)*B - (M+4)*K))
print("P+2Q = 5(...):", sp.factor(P + 2*Q)); print("Q + 2 c1 = 5(...):", sp.factor(Q + 2*c1))
print("c3 mod 3 at M=0:", c3.subs(M, 0) % 3, "; c4 at M=-1 mod 3:", c4.subs(M, -1) % 3, "; c4 at M=4 mod 8:", c4.subs(M, 4) % 8, "; c4 at M=-4 mod 8:", c4.subs(M, -4) % 8)
# certificate for the contiguity relation
Pk = 31*M**6 + 40*M**5*k + 62*M**5 + 25*M**4*k**2 + 70*M**4*k + 46*M**4 + 15*M**3*k**3 + 45*M**3*k**2 + 15*M**3*k + 19*M**3 + 5*M**2*k**4 + 50*M**2*k**3 - 45*M**2*k**2 + 5*M**2*k + 9*M**2 + 25*M*k**4 + 10*M*k**3 - 80*M*k**2 + 45*M*k + 30*k**4 - 60*k**3 + 30*k**2
prev = M*(k - M)/(M + k)**2; nxt = -(M - k)*(M + k + 1)**2/(k + 1)**3
r4 = 5*(M+2)*(M+3)*(M+4)*k**4 - M**3*(M+1)*P - M**3*(M+1)*Q*prev
Rg = k**3*Pk/(M + k)**2
print("(C4) certificate:", sp.simplify(sp.together(Rg.subs(k, k+1)*nxt - Rg - r4)) == 0)
# numerics
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 300; As = [A(n) for n in range(N+6)]
ev = lambda e, m: int(e.subs(M, m))
Bf = lambda m: ev(P, m)*As[m] + ev(Q, m)*As[m-1]
Cf = lambda m: ev(Q, m)*As[m+1] + ev(c1, m)*As[m]
Ef = lambda m: (m+2)*ev(c1, m)*As[m+2] - ev(c2, m)*As[m+1]
Gf = lambda m: ev(c3, m)*As[m+2] - (m+3)*ev(c2, m)*As[m+3]
Kf = lambda m: (m+4)*ev(c3, m)*As[m+4] - ev(c4, m)*As[m+3]
rng = range(1, N)
checks = {
 "relation (M<100)": all(5*(m+2)*(m+3)*(m+4)*S(4, m) == m**3*(m+1)*Bf(m) for m in range(1, 100)),
 "(I1)": all(m*m*Bf(m) == (m+1)**2*Cf(m) for m in rng), "(I2)": all(m*m*Bf(m) == (m+2)*Ef(m) for m in rng),
 "(I3)": all(m*m*(m+2)*Bf(m) == (m+3)*Gf(m) for m in rng), "(I4)": all(m*m*(m+2)*(m+3)*Bf(m) == (m+4)*Kf(m) for m in rng),
 "5|B": all(Bf(m) % 5 == 0 for m in rng), "5|C": all(Cf(m) % 5 == 0 for m in rng),
 "3|G if 3|M": all(Gf(m) % 3 == 0 for m in rng if m % 3 == 0), "3|K if M=2(3)": all(Kf(m) % 3 == 0 for m in rng if m % 3 == 2),
 "8|K if M=4(8)": all(Kf(m) % 8 == 0 for m in rng if m % 8 == 4),
 "T | 24 B": all((24*Bf(m)) % (5*(m+1)**2*(m+2)*(m+3)*(m+4)) == 0 for m in rng),
 "M^3(M+1)^3 | 24 S4 (M<100)": all((24*S(4, m)) % (m**3*(m+1)**3) == 0 for m in range(1, 100)),
 "Bala conj 2 (m=4): n^3(2n+1)^2 | 3 S4(2n) (n<50)": all((3*S(4, 2*n)) % (n**3*(2*n+1)**2) == 0 for n in range(1, 50)),
 "sharp: 12 S4 fails M^3(M+1)^3": any((12*S(4, m)) % (m**3*(m+1)**3) != 0 for m in range(1, 60)),
 "sharp: 8 S4 fails": any((8*S(4, m)) % (m**3*(m+1)**3) != 0 for m in range(1, 60)),
}
for n_, ok in checks.items(): print(f"{n_}: {ok}")
