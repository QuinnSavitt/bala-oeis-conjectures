"""(1) Gosper/Zeilberger-style certificate for the Apery recurrence of A005258:
      (n+1)^2 A_{n+1} - (11n^2+11n+3) A_n - n^2 A_{n-1} = 0,   A_n = sum_k F(n,k), F(n,k) = (-1)^(n+k) C(n,k) C(n+k,k)^2.
    The combination T(k) = (n+1)^2 F(n+1,k) - (11n^2+11n+3) F(n,k) - n^2 F(n-1,k) is hypergeometric in k; find g with T(k) = g(k+1)-g(k).
(2) Exact contiguity relation and certificate for m=3, and reduction of Bala's '3 S_3(2n) == 0 mod n^2 (2n+1)^3'.
"""
import sympy as sp
from sympy.concrete.gosper import gosper_term
from math import comb
n, k, M = sp.symbols('n k M')

def F(nn, kk):
    return (-1) ** (nn + kk) * sp.binomial(nn, kk) * sp.binomial(nn + kk, kk) ** 2

ratio_up = -(n + k + 1) ** 2 / ((n + 1 - k) * (n + 1))      # F(n+1,k)/F(n,k)  (hard-coded; checked numerically below)
ratio_dn = n * (k - n) / (n + k) ** 2                        # F(n-1,k)/F(n,k)
ratio_k = -(n - k) * (n + k + 1) ** 2 / (k + 1) ** 3          # F(n,k+1)/F(n,k)
from fractions import Fraction as Fr
def Fnum(nn, kk):
    return (-1) ** (nn + kk) * comb(nn, kk) * comb(nn + kk, kk) ** 2 if 0 <= kk <= nn else 0
for (nn, kk) in [(5, 2), (7, 3), (9, 0), (6, 5)]:
    assert Fr(Fnum(nn + 1, kk), Fnum(nn, kk)) == Fr(str(ratio_up.subs({n: nn, k: kk})))
    assert Fr(Fnum(nn - 1, kk), Fnum(nn, kk)) == Fr(str(ratio_dn.subs({n: nn, k: kk})))
    assert Fr(Fnum(nn, kk + 1), Fnum(nn, kk)) == Fr(str(ratio_k.subs({n: nn, k: kk})))
print('ratios checked numerically')
print("F(n+1,k)/F(n,k) =", sp.factor(ratio_up), " F(n-1,k)/F(n,k) =", sp.factor(ratio_dn), " F(n,k+1)/F(n,k) =", sp.factor(ratio_k))
r = sp.factor(sp.together((n + 1) ** 2 * ratio_up - (11 * n ** 2 + 11 * n + 3) - n ** 2 * ratio_dn))
print("T/F = r(n,k) =", r)
T = F(n, k) * r
R = gosper_term(T, k)
print("gosper R (g = R*T):", None if R is None else sp.factor(R))
if R is not None:
    Rg = sp.factor(sp.together(R * r))     # g/F = R * r
    print("g(n,k)/F(n,k) =", Rg)
    chk = sp.simplify(sp.together(Rg.subs(k, k + 1) * ratio_k - Rg - r))
    print("certificate identity g(k+1)-g(k) = T(k) holds:", chk == 0)
    # boundary: g(0) = ? and g(n+2) = ? (sum over k = 0..n+1 since F(n+1,k) runs to n+1)
    print("g/F at k=0:", sp.simplify(Rg.subs(k, 0)))
    print("g/F numerator factors:", sp.factor(sp.numer(Rg)), " denominator:", sp.factor(sp.denom(Rg)))

# (2) m = 3 contiguity: from a357559_contig.py: D=(M+2)(M+3)/6, P = M^2 (M+1)(7M^2+5M+1)/10, Q = M^2 (M+1)(2M^2+1)/30
# multiply by 30: 5 (M+2)(M+3) S_3 = 3 M^2 (M+1)(7M^2+5M+1) A_M + M^2 (M+1)(2M^2+1) A_{M-1}
def A(m):
    return sum((-1) ** (m + j) * comb(m, j) * comb(m + j, j) ** 2 for j in range(m + 1))
def S(mm, m):
    return sum((-1) ** (m + j) * j ** mm * comb(m, j) * comb(m + j, j) ** 2 for j in range(m + 1))
ok3 = all(5 * (m + 2) * (m + 3) * S(3, m) == 3 * m * m * (m + 1) * (7 * m * m + 5 * m + 1) * A(m) + m * m * (m + 1) * (2 * m * m + 1) * A(m - 1) for m in range(1, 60))
print("m=3 contiguity (x30) exact for M<60:", ok3)
ratio_prev = M * (k - M) / (M + k) ** 2
r3 = sp.together(5 * (M + 2) * (M + 3) * k ** 3 - 3 * M ** 2 * (M + 1) * (7 * M ** 2 + 5 * M + 1) - M ** 2 * (M + 1) * (2 * M ** 2 + 1) * ratio_prev)
FM = (-1) ** (M + k) * sp.binomial(M, k) * sp.binomial(M + k, k) ** 2
R3 = gosper_term(FM * r3, k)
print("m=3 gosper R:", None if R3 is None else sp.factor(sp.together(R3 * r3)))
# Bala: 3 S_3(2n) == 0 mod n^2 (2n+1)^3 ; equivalently with M = 2n: 3 S_3(M) == 0 mod (M/2)^2 (M+1)^3
print("Bala 3S_3 claim for M even <= 80:", all((3 * S(3, M_)) % ((M_ // 2) ** 2 * (M_ + 1) ** 3) == 0 for M_ in range(2, 81, 2)))
print("v: 12 S_3(M) mod M^2 (M+1)^3, all M<=40:", [ (12 * S(3, m)) % (m * m * (m + 1) ** 3) for m in range(1, 41)])
print("3 S_3(M) mod M^2 (M+1)^3 for odd M:", [(3 * S(3, m)) % (m * m * (m + 1) ** 3) for m in range(1, 40, 2)])
