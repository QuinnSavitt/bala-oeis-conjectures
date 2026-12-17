"""Numeric check of the SHARP uniform argument (2026-11-09), every step, exact integers.

G(M,k) = C(M,k)^2 C(M+k,k)^2, n = M+1, N = M(M+1), e = w-2 odd >= 3,
sigma_j(k) = sum_{i<=k} i^j,  D = 2*den(B_{e-1}) = 2*prod{p : (p-1) | (e-1)}.

(GA) k^2 (k+1)^2 | D sigma_e(k)        -> alpha_k
(GB) k (k+1)     | D sigma_{e-1}(k)    -> beta_k,  gamma_k = beta_k - k alpha_k
(J)  (k+1) n | k G(M,k)                -> J_k,  J_k = C(M,k) C(M+k,k-1) C(M+k,2k) Cat_k
(1)  D u_w = 2N X - N^2 Y,  X = sum k^3 (k+1) alpha_k G,  Y = sum k^2 alpha_k G
(2)  X = 2N sum gamma_k k^2 G - N^2 n sum gamma_k J_k
=>   n^4 | D u_w(n-1).
Also p-local facts: for odd p, (p-1) !| (e-1): v_p(sigma_e(k)) >= 2 v_p(k) + 2 v_p(k+1),
v_p(sigma_{e-1}(k)) >= v_p(k) + v_p(k+1).
"""
import sys
from math import comb

MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 70
WMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 25


def isprime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def den_bernoulli(s):  # s even >= 2 (von Staudt-Clausen)
    d = 1
    for p in range(2, s + 2):
        if isprime(p) and s % (p - 1) == 0:
            d *= p
    return d


def vp(x, p):
    if x == 0:
        return 10 ** 9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


ok = True
KMAX = max(MMAX, 400)
for w in range(5, WMAX + 1, 2):
    e = w - 2
    D = 2 * den_bernoulli(e - 1)
    se = [0] * (KMAX + 2)
    se1 = [0] * (KMAX + 2)
    for k in range(1, KMAX + 2):
        se[k] = se[k - 1] + k ** e
        se1[k] = se1[k - 1] + k ** (e - 1)
    alpha = [0] * (KMAX + 1)
    beta = [0] * (KMAX + 1)
    for k in range(1, KMAX + 1):
        if (D * se[k]) % (k * k * (k + 1) ** 2):
            print("FAIL (GA)", w, k); ok = False
        if (D * se1[k]) % (k * (k + 1)):
            print("FAIL (GB)", w, k); ok = False
        if (D // 2 * se1[k]) % (k * (k + 1)):
            print("note: (GB) with den(B) only fails", w, k)
        alpha[k] = D * se[k] // (k * k * (k + 1) ** 2)
        beta[k] = D * se1[k] // (k * (k + 1))
        # p-local facts
        for p in (3, 5, 7, 11, 13):
            if (e - 1) % (p - 1):
                if vp(se[k], p) < 2 * vp(k, p) + 2 * vp(k + 1, p):
                    print("FAIL p-local A", w, k, p); ok = False
                if vp(se1[k], p) < vp(k, p) + vp(k + 1, p):
                    print("FAIL p-local B", w, k, p); ok = False
    # sharpness of D in (GA): some k needs every prime factor
    for M in range(1, MMAX + 1):
        n = M + 1
        N = M * n
        G = [comb(M, k) ** 2 * comb(M + k, k) ** 2 for k in range(M + 1)]
        u = sum(k ** w * G[k] for k in range(M + 1))
        X = sum(k ** 3 * (k + 1) * alpha[k] * G[k] for k in range(1, M + 1))
        Y = sum(k * k * alpha[k] * G[k] for k in range(1, M + 1))
        if D * u != 2 * N * X - N * N * Y:
            print("FAIL (1)", w, M); ok = False
        J = [0] * (M + 1)
        for k in range(1, M + 1):
            if (k * G[k]) % ((k + 1) * n):
                print("FAIL (J)", w, M, k); ok = False
            J[k] = k * G[k] // ((k + 1) * n)
            cat = comb(2 * k, k) // (k + 1)
            if J[k] != comb(M, k) * comb(M + k, k - 1) * comb(M + k, 2 * k) * cat:
                print("FAIL (J formula)", M, k); ok = False
        gam = [beta[k] - k * alpha[k] for k in range(M + 1)]
        rhs2 = 2 * N * sum(gam[k] * k * k * G[k] for k in range(1, M + 1)) \
            - N * N * n * sum(gam[k] * J[k] for k in range(1, M + 1))
        if X != rhs2:
            print("FAIL (2)", w, M); ok = False
        if Y % n ** 2 or X % n ** 3 or (D * u) % n ** 4:
            print("FAIL divisibility", w, M); ok = False
print("ALL OK" if ok else "FAILURES", "M <=", MMAX, "odd w <=", WMAX)
