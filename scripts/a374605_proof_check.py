# Final check of the two identities in the clean binomial form used in Proof.md, and of the termwise valuations.
#  A374605: a(n) = C(2n,n)^2 C(3n,n)   * sum_{k=0}^{floor((n+1)/2)} C(n,k)^2 C(n+k,k) C(n+1,2k) / ( C(2n,k)^2 C(2n+2k,2k) )
#  A374606: b(n) = C(2n,n)^2 C(3n+1,n) * sum_{k=0}^{floor(n/2)}     C(n,k)^2 C(n,2k) C(n+k+1,k) / ( C(2n,k)^2 C(2n+2k+2,2k) )
#  Claims: n=p-s.  (i) 1<=s<=(p-1)/3  => every A374605 term has v_p = 3 + v_p(C(n+1,2k)) >= 3.
#          (ii) 1<=s<=(p+1)/3 => every A374606 term has v_p = 3 exactly.
import sys
from fractions import Fraction as Fr
from math import comb
from sympy import primerange, legendre_symbol
def a_direct(n): return sum(comb(n,k)**2*comb(n+k,k)*comb(3*n+2*k,n) for k in range(n+1))
def b_direct(n): return sum(comb(n,k)**2*comb(n+k,k)*comb(3*n+2*k+1,n) for k in range(n+1))
def u(n,k): return Fr(comb(n,k)**2*comb(n+k,k)*comb(n+1,2*k), comb(2*n,k)**2*comb(2*n+2*k,2*k))
def w(n,k): return Fr(comb(n,k)**2*comb(n,2*k)*comb(n+k+1,k), comb(2*n,k)**2*comb(2*n+2*k+2,2*k))
def vp(x,p):
    x=Fr(x)
    if x==0: return 99
    v=0; num,den=x.numerator,x.denominator
    while num%p==0: num//=p; v+=1
    while den%p==0: den//=p; v-=1
    return v
N=int(sys.argv[1]) if len(sys.argv)>1 else 100; P=int(sys.argv[2]) if len(sys.argv)>2 else 300
badA=[n for n in range(N+1) if comb(2*n,n)**2*comb(3*n,n)*sum(u(n,k) for k in range((n+1)//2+1))!=a_direct(n)]
badB=[n for n in range(N+1) if comb(2*n,n)**2*comb(3*n+1,n)*sum(w(n,k) for k in range(n//2+1))!=b_direct(n)]
print(f"identities for 0<=n<={N}: A374605 failures {badA}, A374606 failures {badB}")
fA=[];fB=[];cA=cB=0
for p in primerange(5,P):
    for s in range(1,(p-1)//3+1):
        n=p-s; pre=comb(2*n,n)**2*comb(3*n,n)
        for k in range((n+1)//2+1):
            cA+=1
            if vp(pre*u(n,k),p)!=3+vp(comb(n+1,2*k),p): fA.append((p,s,k))
    for s in range(1,(p+1)//3+1):
        n=p-s; pre=comb(2*n,n)**2*comb(3*n+1,n)
        assert 3*n>=2*p+legendre_symbol(p,3)
        for k in range(n//2+1):
            cB+=1
            if vp(pre*w(n,k),p)!=3: fB.append((p,s,k))
print(f"termwise valuations, primes 5<=p<{P}: A374605 {cA} terms, failures {fA[:5]}; A374606 {cB} terms, failures {fB[:5]}")
