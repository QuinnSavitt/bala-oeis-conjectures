# Fit D(M) S_m(M) = P(M) A_M + Q(M) A_{M-1} with polynomials of degree <= d (nullspace of a linear system).
from math import comb
from fractions import Fraction as Fr
from sympy import Matrix, symbols, factor, Poly, Rational
def S(m,n): return sum((-1)**(n+k)*k**m*comb(n,k)*comb(n+k,k)**2 for k in range(n+1))
A=[S(0,n) for n in range(60)]
M=symbols('M')
def fit(m,d,N0=1,rows=None):
    rows = rows or 3*(d+1)+6
    Mat=[]
    for n in range(N0,N0+rows):
        Mat.append([Fr(S(m,n)*n**j) for j in range(d+1)]+[Fr(-A[n]*n**j) for j in range(d+1)]+[Fr(-A[n-1]*n**j) for j in range(d+1)])
    ns=Matrix(Mat).nullspace()
    return ns
for m in (1,2,3):
    for d in range(0,7):
        ns=fit(m,d)
        if ns:
            v=ns[0]; v=v/ v[[i for i in range(len(v)) if v[i]!=0][0]]
            D=sum(v[j]*M**j for j in range(d+1)); P=sum(v[d+1+j]*M**j for j in range(d+1)); Q=sum(v[2*(d+1)+j]*M**j for j in range(d+1))
            print(f"m={m}, d={d}: D = {factor(D)}\n   P = {factor(P)}\n   Q = {factor(Q)}")
            # verify on more values
            ok=all(D.subs(M,n)*S(m,n)==P.subs(M,n)*A[n]+Q.subs(M,n)*A[n-1] for n in range(1,50))
            print("   verified n<50:",ok, " nullspace dim", len(ns))
            break
    else: print(f"m={m}: no contiguity fit deg<=6")
