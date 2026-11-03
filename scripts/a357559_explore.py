# Bala A357559: S_m(n) = sum_k (-1)^(n+k) k^m C(n,k) C(n+k,k)^2 ; S_0 = Apery numbers A005258.
# Conj 1: n^2 (2n+1)^2 | S_2(2n). Conj (formula): n^2(2n+1)^3 | 3 S_3(2n).  Explore structure.
from math import comb, gcd
from fractions import Fraction as Fr
from sympy import Matrix, factorint, Rational, symbols, factor
def S(m,n): return sum((-1)**(n+k)*k**m*comb(n,k)*comb(n+k,k)**2 for k in range(n+1))
A=[S(0,n) for n in range(40)]
# check conjectures
print("conj1 fails:", [n for n in range(1,20) if S(2,2*n)%(n*n*(2*n+1)**2)])
print("3S_3(2n) mod n^2(2n+1)^3 fails:", [n for n in range(1,20) if (3*S(3,2*n))%(n*n*(2*n+1)**3)])
print("S_1(2n) mod n(2n+1)^2 :", [S(1,2*n)%(n*(2*n+1)**2) for n in range(1,12)])
print("S_1(2n) mod n^2(2n+1):", [S(1,2*n)%(n*n*(2*n+1)) for n in range(1,12)])
# odd index: divisibility of S_2(n) by n^2 for all n?
print("S_2(n) mod n^2:", [S(2,n)%(n*n) for n in range(1,16)])
print("S_1(n) mod n:", [S(1,n)%n for n in range(1,16)])
# fit S_m(n) = P(n) A_n + Q(n) A_{n-1} with deg P,Q <= d  (unknown rational coefficients)
def fit(m,d):
    rows=[];rhs=[]
    for n in range(1,2*(d+1)+6):
        rows.append([Fr(n**j) for j in range(d+1)]+[Fr(0)]*0)
    # build matrix: unknowns p_0..p_d, q_0..q_d
    M=[];b=[]
    for n in range(1,2*(d+1)+6):
        M.append([Fr(A[n]*n**j) for j in range(d+1)]+[Fr(A[n-1]*n**j) for j in range(d+1)]); b.append(Fr(S(m,n)))
    Mm=Matrix(M); bb=Matrix(b)
    try:
        sol=Mm.gauss_jordan_solve(bb)[0]
        return sol
    except Exception as e:
        return None
for m in (1,2,3):
    for d in range(0,5):
        sol=fit(m,d)
        if sol is not None and all(x.is_number for x in sol):
            print(f"S_{m}(n) = P A_n + Q A_(n-1), deg {d}: P coeffs {list(sol[:d+1])}, Q coeffs {list(sol[d+1:])}")
            break
    else:
        print(f"S_{m}: no fit with deg<=4")
q=[S(2,2*n)//(n*n*(2*n+1)**2) for n in range(1,10)]
print("quotient S_2(2n)/(n^2(2n+1)^2):",q, [factorint(x) for x in q[:6]])
