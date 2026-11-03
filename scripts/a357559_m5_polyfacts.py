"""Are the m=5 small-prime facts pure polynomial-coefficient facts?  For each (q, residue class), check whether
BOTH coefficients of X_j (as alpha A_{M+j} + beta A_{M+j-1}) vanish mod q on the class; else record the A-congruence needed."""
import sympy as sp
from math import comb
M = sp.symbols('M')
P5 = 55*M**5+160*M**4+260*M**3+125*M**2+3*M-12; Q5 = 5*M**5+10*M**4+15*M**3+M-4
u1 = Q5; w1 = 5*M**4+20*M**3+25*M**2-17*M-12
u2 = 5*M**6+65*M**5+295*M**4+510*M**3+134*M**2-338*M-152
u3 = 55*M**7+830*M**6+4725*M**5+12350*M**4+13242*M**3-538*M**2-9478*M-3528
u4 = 610*M**8+11035*M**7+80185*M**6+296040*M**5+564771*M**4+444485*M**3-121760*M**2-361080*M-120096
u5 = 6765*M**9+149440*M**8+1380655*M**7+6864695*M**6+19519583*M**5+30274235*M**4+18647495*M**3-9439040*M**2-17556968*M-5401440
# X_j = alpha_j * A_{M+j} + beta_j * A_{M+j-1}
X = {2: (-(M+2)*w1, u2), 3: ((M+3)*u2, -u3), 4: (-(M+4)*u3, u4), 5: ((M+5)*u4, -u5)}
Bc = (P5, Q5)   # B5 = P5 A_M + Q5 A_{M-1}
Cc = (u1, -w1)  # C5 = u1 A_{M+1} - w1 A_M
def poly_fact(coefs, q, classes, mod):
    return all(all(int(c.subs(M, r)) % q == 0 for c in coefs) for r in classes)  # polynomial residues depend on r mod q only if mod | ... (we take mod = q here)
facts = [("4|X2 all M", X[2], 4, range(4)), ("8|X4 all M", X[4], 8, range(8)), ("16|X4, M=4 mod 8", X[4], 16, [4, 12]),
         ("8|X5 all M", X[5], 8, range(8)), ("3|X3 all", X[3], 3, range(3)), ("3|X4 all", X[4], 3, range(3)), ("3|X5 all", X[5], 3, range(3)),
         ("9|X5 all", X[5], 9, range(9)), ("25|X5 all", X[5], 25, range(25)), ("5|X2 all", X[2], 5, range(5)), ("5|X3 all", X[3], 5, range(5)), ("5|X4 all", X[4], 5, range(5)),
         ("2|B5 all", Bc, 2, range(2)), ("5|B5 all", Bc, 5, range(5)), ("5|C5 all", Cc, 5, range(5))]
for name, coefs, q, classes in facts:
    both = all(all(int(c.subs(M, r)) % q == 0 for c in coefs) for r in classes)
    print(f"{name}: pure polynomial fact: {both};  coefficient residues per class:",
          {r: tuple(int(c.subs(M, r)) % q for c in coefs) for r in classes} if not both else "")
# Apery numbers mod small prime powers: periodicity?
def A(n): return sum((-1)**(n+j)*comb(n,j)*comb(n+j,j)**2 for j in range(n+1))
As = [A(n) for n in range(300)]
for q in (4, 8, 16, 9, 25):
    seq = [a % q for a in As]
    per = next((p for p in range(1, 150) if all(seq[i] == seq[i+p] for i in range(150))), None)
    print(f"A_n mod {q}: first 24: {seq[:24]}  period(if <150): {per}")
