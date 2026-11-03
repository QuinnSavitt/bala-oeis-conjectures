# Companion A374606: b(n) = sum_k C(n,k)^2 C(n+k,k) C(3n+2k+1,n). Bala: p^3 | b(n) for n in [(2p+(p/3))/3, p-1].
# Whipple with a=-n, d=n+3/2, e=f=1 gives  b(n) = C(2n,n)^2 C(3n+1,n) * sum_k w_k,
#   w_k = (-n)_k^2 (-(n-1)/2)_k (-n/2)_k / ( k! (n+3/2)_k (-2n)_k^2 ).
import sys
from fractions import Fraction as Fr
from math import comb, factorial
from sympy import primerange, legendre_symbol

def b_direct(n): return sum(comb(n,k)**2*comb(n+k,k)*comb(3*n+2*k+1,n) for k in range(n+1))
def poch(x,k):
    r=Fr(1)
    for i in range(k): r*=(x+i)
    return r
def w(n,k):
    return poch(Fr(-n),k)**2*poch(Fr(-(n-1),2),k)*poch(Fr(-n,2),k)/(factorial(k)*poch(Fr(n)+Fr(3,2),k)*poch(Fr(-2*n),k)**2)
def w_fact(n,k):
    # closed form: n!^2/(n-k)!^2 * n!/(n-2k)! * (2n+2)!(n+k+1)!/((2n+2k+2)!(n+1)!) * (2n-k)!^2/(2n)!^2 / k!
    if 2*k>n: return Fr(0)
    return Fr(factorial(n)**2,factorial(n-k)**2)*Fr(factorial(n),factorial(n-2*k))*Fr(factorial(2*n+2)*factorial(n+k+1),factorial(2*n+2*k+2)*factorial(n+1))*Fr(factorial(2*n-k)**2,factorial(2*n)**2)/factorial(k)
def vp(x,p):
    x=Fr(x)
    if x==0: return 99
    v=0; num,den=x.numerator,x.denominator
    while num%p==0: num//=p; v+=1
    while den%p==0: den//=p; v-=1
    return v
N=60
bad=[n for n in range(N+1) if comb(2*n,n)**2*comb(3*n+1,n)*sum(w(n,k) for k in range(n+1))!=b_direct(n)]
bad2=[n for n in range(N+1) if any(w(n,k)!=w_fact(n,k) for k in range(n+1))]
print("A374606 Whipple identity failures n<=%d:"%N, bad, " factorial-form failures:", bad2)
fails=[]; checked=0; minv={}
for p in primerange(5,150):
    lo = (2*p+legendre_symbol(p,3))//3
    assert 3*lo == 2*p+legendre_symbol(p,3)
    for n in range(lo,p):
        pre=comb(2*n,n)**2*comb(3*n+1,n)
        for k in range(n//2+1):
            T=pre*w_fact(n,k); checked+=1
            v=vp(T,p)
            if v<3: fails.append((p,n,k,v))
        # also check Bala's range is sharp: n = lo-1 should fail p^3 typically
    if vp(b_direct(lo-1),p)>=3: minv[p]=vp(b_direct(lo-1),p)
print("A374606 termwise v_p>=3 in Bala's range, primes<150: checked",checked,"failures",fails[:10])
print("primes where p^3 | b(lo-1) anyway:",minv)
