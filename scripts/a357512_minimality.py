"""Minimality of the exceptional sets in Bala's A357512 conjecture (paper a357512, Proposition 1.3(b)).

u_w(M) = sum_{k=0}^{M} k^w C(M,k)^2 C(M+k,k)^2,  P(m) = {odd primes p : (p-1) | 2m-2}.
For each m in [MMIN, MMAX] and each p in P(m), find the smallest power n = p^r (r >= 1) with
n^4 not dividing u_{2m+1}(n-1). Such an n is divisible by no prime other than p, so every admissible
set of primes must contain p; hence P(m) is the least admissible set. Exact integer arithmetic.

Usage: python a357512_minimality.py [MMAX=100] [MMIN=2]
"""
import sys


def isprime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def u_mod(w, M, mod):
    s, c1, c2 = 0, 1, 1  # c1 = C(M,k), c2 = C(M+k,k)
    for k in range(M + 1):
        if k > 0:
            c1 = c1 * (M - k + 1) // k
            c2 = c2 * (M + k) // k
        s = (s + pow(k, w, mod) * ((c1 * c2) % mod) ** 2) % mod
    return s


def main():
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    mmin = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    worst = 0
    for m in range(mmin, mmax + 1):
        w = 2 * m + 1
        P = [p for p in range(3, 2 * m) if isprime(p) and (2 * m - 2) % (p - 1) == 0]
        wit = []
        for p in P:
            found = None
            for r in range(1, 4):
                n = p ** r
                if u_mod(w, n - 1, n ** 4) != 0:
                    found = r
                    break
            if found is None:
                print(f"m={m}: NO WITNESS for p={p} (p^r, r <= 3)")
                sys.exit(1)
            worst = max(worst, found)
            wit.append((p, f"{p}^{found}"))
        print(m, P, wit, flush=True)
    print(f"OK: every p in P(m) is necessary for {mmin} <= m <= {mmax}; largest exponent r = {worst}")


if __name__ == "__main__":
    main()
