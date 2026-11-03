"""Independent derivation of chain cofactors alpha_j, beta_j (forward transfer matrices, inverted), check Z[M]
integrality, and compare with the prover's coefficients (obtained by exec'ing the prover's first 48 lines).
Dumps both to chain_m{m}.txt (repr of integer coefficient lists, low degree first)."""
import re, sys, json, os
import sympy as sp
REPO = "."   # run from the repository root
OUT = os.path.join("certificates", "independent")
M = sp.symbols('M')
r = lambda n: 11*n**2 + 11*n + 3
for m in [int(a) for a in sys.argv[1:]]:
    txt = open(os.path.join(REPO, "data", f"a357559_pipeline_m{m}.txt")).read()
    P = sp.Poly(sp.sympify(re.search(r"P = (.*)", txt).group(1)), M)
    Q = sp.Poly(sp.sympify(re.search(r"Q = (.*)", txt).group(1)), M)
    a = 3 if m % 2 == 0 else 2; b0 = 1 if m % 2 == 0 else 2
    g = sp.Poly(M**a*(M+1)**b0, M)
    Pp, rem1 = P.div(g); Qp, rem2 = Q.div(g)
    assert rem1.is_zero and rem2.is_zero
    # check gcd(Pp,Qp) = 1 (so g really is gcd)
    gg = sp.gcd(Pp, Qp)
    assert gg.degree() == 0, gg
    mine = {0: (Pp, Qp)}
    W = sp.eye(2)
    for j in range(1, m+1):
        n = M + j - 1
        Tn = sp.Matrix([[sp.Rational(1)*r(n)/(n+1)**2, n**2/(n+1)**2], [1, 0]])
        W = (Tn*W).applyfunc(sp.cancel)            # v_{M+j} = W v_M
        Winv = W.inv().applyfunc(sp.cancel)
        row = (sp.Matrix([[Pp.as_expr(), Qp.as_expr()]])*Winv).applyfunc(sp.cancel)   # B = row . v_{M+j}
        if j == 1: fac = M**2/(M+1)**2
        else: fac = M**2*sp.prod([M+i for i in range(2, j)])/(M+j)
        al = sp.cancel(fac*row[0]); be = sp.cancel(fac*row[1])
        assert al.is_polynomial(M) and be.is_polynomial(M), (m, j)
        alP, beP = sp.Poly(al, M), sp.Poly(be, M)
        assert all(c.is_integer for c in alP.coeffs() + beP.coeffs()), (m, j, 'non-integer coefficients')
        mine[j] = (alP, beP)
    # prover's version
    src = open(os.path.join(REPO, "scripts", "a357559_valuation_prover.py")).read().split('\n')
    head = '\n'.join(src[12:48])   # the prover's setup: reads data/ relative to the repository root
    ns = {'REPO': REPO, 'm': m}
    saved = sys.argv; sys.argv = ['prover', str(m)]
    exec(head, ns)
    sys.argv = saved
    assert ns['m'] == m
    same = True; intok = True
    for j in range(0, m+1):
        pa, pb = ns['coef'][j]
        pa, pb = sp.Poly(pa, ns['M']), sp.Poly(pb, ns['M'])
        intok &= all(c.is_integer for c in pa.coeffs() + pb.coeffs())
        if [int(c) for c in pa.all_coeffs()] != [int(c) for c in mine[j][0].all_coeffs()] or \
           [int(c) for c in pb.all_coeffs()] != [int(c) for c in mine[j][1].all_coeffs()]:
            same = False; print('  mismatch at j', j)
    json.dump({j: ([int(c) for c in reversed(mine[j][0].all_coeffs())], [int(c) for c in reversed(mine[j][1].all_coeffs())]) for j in mine},
              open(os.path.join(OUT, f"chain_m{m}.json"), 'w'))
    print(f"m={m}: independent cofactors in Z[M]: True; prover cofactors integer: {intok}; identical to prover: {same}; "
          f"degrees {[mine[j][0].degree() for j in range(m+1)]}", flush=True)
