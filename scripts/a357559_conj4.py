"""Bala's formula conjecture (A357559): 3 S_3(2n) == 0 mod n^2 (2n+1)^3.
With the m=3 contiguity relation  5 (M+2)(M+3) S_3(M) = M^2 (M+1) B3(M),  B3 = 3(7M^2+5M+1) A_M + (2M^2+1) A_{M-1},
the claim for M = 2n is   5 (M+1)^2 (M+2)(M+3) | 12 B3(M).   Test the pieces numerically and find the sharp general statement.
"""
from math import comb, gcd
def A(n): return sum((-1) ** (n + j) * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
def S(m, n): return sum((-1) ** (n + j) * j ** m * comb(n, j) * comb(n + j, j) ** 2 for j in range(n + 1))
N = 200
As = [A(n) for n in range(N + 4)]
B3 = lambda M: 3 * (7 * M * M + 5 * M + 1) * As[M] + (2 * M * M + 1) * As[M - 1]
print("relation m=3 exact M<60:", all(5 * (M + 2) * (M + 3) * S(3, M) == M * M * (M + 1) * B3(M) for M in range(1, 60)))
print("(M+1)^2 | B3:", all(B3(M) % (M + 1) ** 2 == 0 for M in range(1, N)))
print("(M+2) | c*B3, minimal c:", {c: all((c * B3(M)) % (M + 2) == 0 for M in range(1, N)) for c in (1, 2, 3, 4, 6, 12)})
print("(M+3) | c*B3, minimal c:", {c: all((c * B3(M)) % (M + 3) == 0 for M in range(1, N)) for c in (1, 2, 3, 4, 6, 12)})
print("(M+2)(M+3) | c*B3:", {c: all((c * B3(M)) % ((M + 2) * (M + 3)) == 0 for M in range(1, N)) for c in (1, 2, 3, 4, 6, 12, 24)})
print("5 | B3:", all(B3(M) % 5 == 0 for M in range(1, N)))
print("full: 5(M+1)^2(M+2)(M+3) | c*B3:", {c: all((c * B3(M)) % (5 * (M + 1) ** 2 * (M + 2) * (M + 3)) == 0 for M in range(1, N)) for c in (1, 2, 3, 4, 6, 12, 24)})
print("conj4 (even M): 3 S_3(M) mod (M/2)^2 (M+1)^3 == 0:", all((3 * S(3, M)) % ((M // 2) ** 2 * (M + 1) ** 3) == 0 for M in range(2, 80, 2)))
print("general: c S_3(M) mod M^2 (M+1)^3 for M<40, c=12:", [(12 * S(3, M)) % (M * M * (M + 1) ** 3) for M in range(1, 40)])
# residues of B3 modulo (M+2), (M+3) to see the pattern
print("B3 mod (M+2):", [B3(M) % (M + 2) for M in range(1, 30)])
print("B3 mod (M+3):", [B3(M) % (M + 3) for M in range(1, 30)])
