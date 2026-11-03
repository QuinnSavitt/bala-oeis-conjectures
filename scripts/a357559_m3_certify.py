"""Certify the m=3 proof for A357559 (Bala's conjecture 4 and the sharp form M^2 (M+1)^3 | 6 S_3(M)).
(1) Symbolic: Gosper certificate for the contiguity relation (C3); the coefficient identities (I1)-(I3).
(2) Numeric: every lemma for M <= 300."""
import sympy as sp
from math import comb, gcd
M, k = sp.symbols('M k')
rec = lambda n: 11*n**2 + 11*n + 3
Q = 13*M**3 + 66*M**2 + 94*M + 38
R = 72*M**4 + 510*M**3 + 1273*M**2 + 1295*M + 441
# (1a) certificate for (C3): 5(M+2)(M+3) S_3 = 3M^2(M+1)(7M^2+5M+1) A_M + M^2(M+1)(2M^2+1) A_{M-1}
prev = M*(k - M)/(M + k)**2                      # F(M-1,k)/F(M,k)
nxt = -(M - k)*(M + k + 1)**2/(k + 1)**3          # F(M,k+1)/F(M,k)
r3 = 5*(M+2)*(M+3)*k**3 - 3*M**2*(M+1)*(7*M**2+5*M+1) - M**2*(M+1)*(2*M**2+1)*prev
P = 19*M**4 + 25*M**3*k + 9*M**3 + 15*M**2*k**2 + 10*M**2*k - 8*M**2 + 5*M*k**3 + 15*M*k**2 - 25*M*k + 7*M + 10*k**3 - 15*k**2 + 5*k
Rg = k**3*P/(M + k)**2
print("(C3) certificate g(k+1)-g(k) = r3(k) F(k) holds:", sp.simplify(sp.together(Rg.subs(k, k+1)*nxt - Rg - r3)) == 0)
print("   g/F at k=0 is 0:", sp.simplify(Rg.subs(k, 0)) == 0, "; denominator of g/F at k=M+1 is (2M+1)^2 != 0")
# (1b) coefficient identities
print("(I1) 3M^2(7M^2+5M+1) - (2M^2+1) rec(M) = -(M+1)^2 (M^2+5M+3):", sp.expand(3*M**2*(7*M**2+5*M+1) - (2*M**2+1)*rec(M) + (M+1)**2*(M**2+5*M+3)) == 0)
print("(I2) (2M^2+1)(M+1)^2 + (M^2+5M+3) rec(M+1) = (M+2) Q:", sp.expand((2*M**2+1)*(M+1)**2 + (M**2+5*M+3)*rec(M+1) - (M+2)*Q) == 0)
print("(I3) Q rec(M+2) + (M+2)^3 (M^2+5M+3) = 2 (M+3) R:", sp.expand(Q*rec(M+2) + (M+2)**3*(M**2+5*M+3) - 2*(M+3)*R) == 0)
print("(5) 3(7M^2+5M+1) + 2(2M^2+1) = 5(5M^2+3M+1):", sp.expand(3*(7*M**2+5*M+1) + 2*(2*M**2+1) - 5*(5*M**2+3*M+1)) == 0)
print("(5') 2M^2+1 - 2(M^2+5M+3) = -5(2M+1):", sp.expand(2*M**2+1 - 2*(M**2+5*M+3) + 5*(2*M+1)) == 0)
# (2) numerics
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
def S(m, n): return sum((-1)**(n+j)*j**m*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
N = 300
As = [A(n) for n in range(N+5)]
Qf = lambda m: 13*m**3 + 66*m**2 + 94*m + 38
Rf = lambda m: 72*m**4 + 510*m**3 + 1273*m**2 + 1295*m + 441
B3 = lambda m: 3*(7*m*m+5*m+1)*As[m] + (2*m*m+1)*As[m-1]
C3 = lambda m: (2*m*m+1)*As[m+1] - (m*m+5*m+3)*As[m]
E = lambda m: Qf(m)*As[m+1] - (m+2)*(m*m+5*m+3)*As[m+2]
G = lambda m: (m+3)*Qf(m)*As[m+3] - 2*Rf(m)*As[m+2]
rng = range(1, N)
checks = {
 "(C3) relation exact (M<120)": all(5*(m+2)*(m+3)*S(3, m) == m*m*(m+1)*B3(m) for m in range(1, 120)),
 "(I1) M^2 B3 = (M+1)^2 C3": all(m*m*B3(m) == (m+1)**2*C3(m) for m in rng),
 "(I2) (M+1)^2 C3 = (M+2) E": all((m+1)**2*C3(m) == (m+2)*E(m) for m in rng),
 "(I3) (M+1)^2 (M+2) C3 = (M+3) G": all((m+1)**2*(m+2)*C3(m) == (m+3)*G(m) for m in rng),
 "(M+2) | C3": all(C3(m) % (m+2) == 0 for m in rng),
 "(M+3) | 2 C3": all((2*C3(m)) % (m+3) == 0 for m in rng),
 "5 | C3": all(C3(m) % 5 == 0 for m in rng),
 "(M+2) | 2 B3": all((2*B3(m)) % (m+2) == 0 for m in rng),
 "(M+3) | 3 B3": all((3*B3(m)) % (m+3) == 0 for m in rng),
 "3 | G when 3 | M": all(G(m) % 3 == 0 for m in rng if m % 3 == 0),
 "E even when M even": all(E(m) % 2 == 0 for m in rng if m % 2 == 0),
 "G even when M odd": all(G(m) % 2 == 0 for m in rng if m % 2 == 1),
 "5 | B3": all(B3(m) % 5 == 0 for m in rng),
 "5(M+2)(M+3) | 6 B3": all((6*B3(m)) % (5*(m+2)*(m+3)) == 0 for m in rng),
 "(M+1)^3 | 2 S_3 (M<120)": all((2*S(3, m)) % (m+1)**3 == 0 for m in range(1, 120)),
 "M^2 (M+1) | 6 S_3 (M<120)": all((6*S(3, m)) % (m*m*(m+1)) == 0 for m in range(1, 120)),
 "M^2 (M+1)^3 | 6 S_3 (M<120)": all((6*S(3, m)) % (m*m*(m+1)**3) == 0 for m in range(1, 120)),
 "Bala conj 4: n^2 (2n+1)^3 | 3 S_3(2n) (n<60)": all((3*S(3, 2*n)) % (n*n*(2*n+1)**3) == 0 for n in range(1, 60)),
 "sharpness: 3 S_3(M) mod M^2 (M+1)^3 != 0 for some M": any((3*S(3, m)) % (m*m*(m+1)**3) != 0 for m in range(1, 60)),
 "sharpness: 6 S_3(M) mod M^3 != 0 for some M": any((6*S(3, m)) % (m**3) != 0 for m in range(2, 60)),
 "sharpness: 6 S_3(M) mod (M+1)^4 != 0 for some M": any((6*S(3, m)) % ((m+1)**4) != 0 for m in range(1, 60)),
}
for name, ok in checks.items(): print(f"{name}: {ok}")
