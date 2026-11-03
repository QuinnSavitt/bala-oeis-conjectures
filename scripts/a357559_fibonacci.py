"""Leading coefficients of the contiguity relations D_m S_m = P_m A_M + Q_m A_{M-1} (normalised: D_m = 5 prod_{j=2}^m (M+j), leading coeff 5).
Observation: lc(P_m) = F_{m+5}, lc(Q_m) = F_m (Fibonacci).  Consistency with the asymptotics S_m(M)/A_M ~ (phi M)^m
(Kotesovec's formula for A357559) and A_{M-1}/A_M -> phi^{-5}:  F_{m+5} + F_m phi^{-5} = 5 phi^m  (exact identity, Binet)."""
import re, sympy as sp
M = sp.symbols('M')
fib = [0, 1]
for _ in range(40): fib.append(fib[-1] + fib[-2])
data = {1: ("5*(M+1)", "M*(8*M+5)", "M**2"), 2: ("5*(M+2)", "M**2*(13*M+7)", "M**2*(M-1)"),
        3: ("5*(M+2)*(M+3)", "3*M**2*(M+1)*(7*M**2+5*M+1)", "M**2*(M+1)*(2*M**2+1)")}
for m in range(4, 9):
    try:
        txt = open(f"data/a357559_pipeline_m{m}.txt").read()
        data[m] = tuple(re.search(rf"{x} = (.*)", txt).group(1) for x in ("D", "P", "Q"))
    except FileNotFoundError:
        pass
if 4 not in data: data[4] = ("5*(M+2)*(M+3)*(M+4)", "M**3*(M+1)*(34*M**3+74*M**2+70*M+21)", "3*M**3*(M+1)*(M**3+M**2-1)")
if 5 not in data: data[5] = ("5*(M+2)*(M+3)*(M+4)*(M+5)", "M**2*(M+1)**2*(55*M**5+160*M**4+260*M**3+125*M**2+3*M-12)", "M**2*(M+1)**2*(5*M**5+10*M**4+15*M**3+M-4)")
for m in sorted(data):
    D, P, Q = (sp.Poly(sp.sympify(e), M) for e in data[m])
    lD, lP, lQ = D.LC(), P.LC(), Q.LC()
    print(f"m={m}: deg D={D.degree()}, deg P={P.degree()}, deg Q={Q.degree()};  lc D={lD}, lc P={lP} (F_{m+5}={fib[m+5]}), lc Q={lQ} (F_{m}={fib[m]})",
          "OK" if (lD, lP, lQ) == (5, fib[m + 5], fib[m]) else "MISMATCH")
phi = (1 + sp.sqrt(5)) / 2
print("Binet identity F_{m+5} + F_m phi^-5 = 5 phi^m (symbolic, m=1..12):", all(sp.simplify(fib[m + 5] + fib[m] * phi ** -5 - 5 * phi ** m) == 0 for m in range(1, 13)))
