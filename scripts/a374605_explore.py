# A374605: a(n) = sum_k C(n,k)^2 C(n+k,k) C(3n+2k,n).  Bala: p>=5, ceil((2p+1)/3)<=n<=p-1  =>  p^3 | a(n).
# Explore v_p(a(n)) for all n<p, and the general family m: C((m+1)n+mk, n).
import sys
from math import comb
from sympy import primerange

def a(n, m=2):
    return sum(comb(n,k)**2*comb(n+k,k)*comb((m+1)*n+m*k, n) for k in range(n+1))

def vp(x, p):
    if x == 0: return 99
    v = 0
    while x % p == 0:
        x //= p; v += 1
    return v

m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
P = int(sys.argv[2]) if len(sys.argv) > 2 else 60
for p in primerange(5, P):
    lo = -(-(m*p+1)//(m+1))
    vals = [vp(a(n,m), p) for n in range(1, p)]
    bad = [n for n in range(lo, p) if vals[n-1] < 3]
    print(f"p={p} lo={lo} v_p(a(n)) n=1..p-1: {vals}  bad={bad}")
