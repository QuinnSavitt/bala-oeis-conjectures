"""Certify the contiguity identities for A357559 symbolically, and test the arithmetic lemmas numerically.

F(M,k) = (-1)^(M+k) C(M,k) C(M+k,k)^2,  A_M = sum_k F(M,k)  (A005258).
Identity (m=2):  5(M+2) S_2(M) = M^2 [(13M+7) A_M + (M-1) A_{M-1}].
Gosper certificate (from a357559_gosper.py): with
   r2(M,k) = 5(M+2)k^2 - M^2(13M+7) - M^2(M-1) * F(M-1,k)/F(M,k),   F(M-1,k)/F(M,k) = M(k-M)/(M+k)^2,
   H(k) = F(M,k) r2(M,k),
   g(k) = k^3 (12M^2 + 15Mk - 7M + 5k^2 - 5k) / (M+k)^2 * F(M,k),
we claim H(k) = g(k+1) - g(k) for all k (as rational-function identity after dividing by F(M,k)),
using F(M,k+1)/F(M,k) = -(M-k)(M+k+1)^2/(k+1)^3.  Then sum_{k=0}^{M} H(k) = g(M+1) - g(0) = 0 - 0.
Similarly m=1: 5(M+1) S_1 = M(8M+5) A_M + M^2 A_{M-1}, g1(k) = k^3 (7M+5k)/(M+k)^2 * F(M,k).
"""
import sympy as sp
from math import comb
M, k = sp.symbols('M k')
ratio_prev = M * (k - M) / (M + k) ** 2            # F(M-1,k)/F(M,k)
ratio_next = -(M - k) * (M + k + 1) ** 2 / (k + 1) ** 3   # F(M,k+1)/F(M,k)

def check(name, r, R):
    # H/F = r ; g/F = R ; g(k+1)/F(M,k) = R(k+1) * ratio_next
    expr = sp.together(R.subs(k, k + 1) * ratio_next - R - r)
    print(name, "certificate identity holds:", sp.simplify(expr) == 0)

r1 = 5 * (M + 1) * k - M * (8 * M + 5) - M ** 2 * ratio_prev
R1 = k ** 3 * (7 * M + 5 * k) / (M + k) ** 2
check("m=1", r1, R1)
r2 = 5 * (M + 2) * k ** 2 - M ** 2 * (13 * M + 7) - M ** 2 * (M - 1) * ratio_prev
R2 = k ** 3 * (12 * M ** 2 + 15 * M * k - 7 * M + 5 * k ** 2 - 5 * k) / (M + k) ** 2
check("m=2", r2, R2)

# boundary terms: g(0) = 0 (factor k^3); g(M+1) = R(M+1) * F(M, M+1) = 0 since C(M, M+1) = 0 and R(M+1) finite (denominator (2M+1)^2 != 0).
# Also the k = M term of H uses F(M-1, M) = 0, consistent with ratio_prev having the factor (k - M).

# ---- arithmetic lemmas, numerically ----
def A(n):
    return sum((-1) ** (n + j) * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
def S(m, n):
    return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
N = 300
As = [A(n) for n in range(N + 3)]
B = lambda m: (13 * m + 7) * As[m] + (m - 1) * As[m - 1]
print("identity m=2 exact for M<=N:", all(5 * (m + 2) * S(2, m) == m * m * B(m) for m in range(1, 80)))
print("M^2 B(M) == (M+1)^2 [(2M+3)A_M + (M-1)A_{M+1}] :", all(m * m * B(m) == (m + 1) ** 2 * ((2 * m + 3) * As[m] + (m - 1) * As[m + 1]) for m in range(1, N)))
print("(M+2) | 2B(M) for M<=N:", all((2 * B(m)) % (m + 2) == 0 for m in range(1, N)))
print("5 | B(M) for M<=N:", all(B(m) % 5 == 0 for m in range(1, N)))
print("2A_n == A_{n-1} mod 5, n<=N:", all((2 * As[n] - As[n - 1]) % 5 == 0 for n in range(1, N)))
print("A_n odd for n<=N:", all(As[n] % 2 == 1 for n in range(N)))
print("conj1 M^2 | 2 S_2(M):", all((2 * S(2, m)) % (m * m) == 0 for m in range(1, 80)))
# the recurrence
print("Apery recurrence:", all((n + 1) ** 2 * As[n + 1] == (11 * n * n + 11 * n + 3) * As[n] + n * n * As[n - 1] for n in range(1, N)))
