"""Try to certify the contiguity identities for Bala's moment sums by Gosper's algorithm (sympy).
F(M,k) = (-1)^(M+k) C(M,k) C(M+k,k)^2  (Apery summand, A_M = sum_k F(M,k)).
Claim (m=2):  5(M+2) * sum_k k^2 F(M,k) = M^2 (13M+7) sum_k F(M,k) + M^2 (M-1) sum_k F(M-1,k).
Set H(k) = 5(M+2) k^2 F(M,k) - M^2(13M+7) F(M,k) - M^2(M-1) F(M-1,k) = F(M,k) * r(M,k) with r rational.
Gosper: find rational R(M,k) with H(k) = G(k+1) - G(k), G(k) = R(M,k) * F(M,k)   (then sum over k telescopes to 0).
Also m=1: 5(M+1) S_1(M) = M(8M+5) A_M + M^2 A_{M-1}.
"""
import sympy as sp
from sympy import symbols, binomial, factorial, simplify, factor, gammasimp, combsimp, rf
from sympy.concrete.gosper import gosper_term, gosper_sum
M, k = symbols('M k', integer=True, positive=True)

def F(MM, kk):
    return (-1)**(MM + kk) * binomial(MM, kk) * binomial(MM + kk, kk)**2

# ratio F(M-1,k)/F(M,k) as a rational function of k
ratio = sp.simplify(gammasimp(F(M - 1, k) / F(M, k)))
print("F(M-1,k)/F(M,k) =", factor(ratio))

for m, D, P, Q in [(1, 5 * (M + 1), M * (8 * M + 5), M**2), (2, 5 * (M + 2), M**2 * (13 * M + 7), M**2 * (M - 1))]:
    r = D * k**m - P - Q * ratio
    r = factor(sp.together(r))
    print(f"m={m}: r(M,k) =", r)
    H = F(M, k) * r
    t = gosper_term(H, k)
    print(f"m={m}: gosper_term =", None if t is None else factor(t))
    if t is not None:
        # certificate: G(k) = t(k) * ... sympy returns G/H? gosper_term returns the rational function R such that
        # H(k) = R(k+1) H(k+1) - R(k) H(k)  (check documentation); verify numerically instead:
        import random
        for _ in range(3):
            Mv = random.randint(3, 9)
            lhs = sum((H.subs(M, Mv)).subs(k, kk) for kk in range(0, Mv + 1))
            print("   sum over k of H at M =", Mv, "->", sp.simplify(lhs))
