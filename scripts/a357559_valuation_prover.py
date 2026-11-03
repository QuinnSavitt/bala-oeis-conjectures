"""Automated valuation proof for the A357559 family (Bala's conjectures 2-3 at a fixed m).

Given the contiguity relation D S_m = g B with g = M^a (M+1)^b0 (from data/a357559_pipeline_m{m}.txt) and the chain
identities (I1) M^2 B = (M+1)^2 X_1, (Ij) M^2 (M+2)...(M+j-1) B = (M+j) X_j (2 <= j <= m), where
X_j = alpha_j A_{M+j} + beta_j A_{M+j-1} (X_0 := B = Pp A_M + Qp A_{M-1}), this script proves
    T | c B,   T = 5 (M+1)^2 prod_{j=2}^m (M+j),
hence M^a (M+1)^{b0+2} | c S_m(M), by a finite case analysis over residue classes of M modulo prime powers.
Allowed facts about Apery numbers A_n (A005258): the Lucas congruence A_{pa+b} = A_a A_b (mod p) for odd primes p
(Lean: Apery.A_lucas) and A_n odd for all n (p = 2).  Everything else is a polynomial congruence on a residue class,
checked exhaustively (a polynomial f(r + p^e t) mod p^E depends only on t mod p^{E-e}).
Usage: python a357559_valuation_prover.py m [c] [--even] [--maxe E] [--cert]
"""
import sys, re, math
from math import comb
import sympy as sp

args = [a for a in sys.argv[1:] if not a.startswith('--') and sys.argv[sys.argv.index(a) - 1] not in ('--maxe', '--E')]
m = int(args[0]); c_given = int(args[1]) if len(args) > 1 else None
EVEN = '--even' in sys.argv
MAXE = int(sys.argv[sys.argv.index('--maxe') + 1]) if '--maxe' in sys.argv else 11
EXTRA = int(sys.argv[sys.argv.index("--E") + 1]) if "--E" in sys.argv else 4
M = sp.symbols('M')
txt = open(f"data/a357559_pipeline_m{m}.txt").read()
D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
rec = lambda n: 11*n**2 + 11*n + 3
g = sp.gcd(sp.Poly(P, M), sp.Poly(Q, M)).as_expr(); Pp, Qp = sp.expand(sp.cancel(P/g)), sp.expand(sp.cancel(Q/g))
gf = sp.factor_list(g)[1]; a_exp = dict((str(f), e) for f, e in gf)
a_, b0 = a_exp.get('M', 0), a_exp.get('M + 1', 0)
assert sp.expand(D - 5*sp.prod([M + j for j in range(2, m + 1)])) == 0, "D not of the expected shape"
assert sp.expand(g - M**a_*(M+1)**b0) == 0, f"gcd(P,Q) = {g} not of the expected shape"


def shifted(j):
    aj, ajm1 = sp.symbols(f'a{j} a{j-1}'); cur, prev = aj, ajm1
    for t in range(j-1, -1, -1):
        n = M + t; new = ((n+1)**2*cur - rec(n)*prev)/n**2; cur, prev = prev, new
    return cur, prev, aj, ajm1


coef = {0: (Pp, Qp)}
for j in range(1, m+1):
    A0, Am1, aj, ajm1 = shifted(j)
    num, den = sp.fraction(sp.together(Pp*A0 + Qp*Am1)); Pn = sp.Poly(sp.expand(num), aj, ajm1); cs = dict(zip(Pn.monoms(), Pn.coeffs()))
    ca, cb = cs.get((1, 0), 0), cs.get((0, 1), 0)
    f = (M+1)**2 if j == 1 else (M+1)**2*sp.prod([M+i for i in range(2, j+1)])
    al, be = sp.cancel(ca/f), sp.cancel(cb/f)
    assert al.is_polynomial(M) and be.is_polynomial(M) and all(c.is_integer for c in sp.Poly(al, M).coeffs() + sp.Poly(be, M).coeffs()), f"j={j}: cofactor not in Z[M]"
    coef[j] = (sp.expand(al), sp.expand(be))


def A(n): return sum((-1)**(n+jj)*comb(n, jj)*comb(n+jj, jj)**2 for jj in range(n+1))
def S(mm, n): return sum((-1)**(n+jj)*jj**mm*comb(n, jj)*comb(n+jj, jj)**2 for jj in range(n+1))


N = 200; As = [A(n) for n in range(N+m+3)]
ev = lambda e, n: int(e.subs(M, n))
X = {j: (lambda n, j=j: ev(coef[j][0], n)*As[n+j] + ev(coef[j][1], n)*As[n+j-1]) for j in range(0, m+1)}
ok_rel = all(ev(D, n)*S(m, n) == n**a_*(n+1)**b0*X[0](n) for n in range(1, N))   # numeric only; the symbolic proof is the Gosper certificate (scripts/independent/check_cert.py)
ok_I1 = all(n*n*X[0](n) == (n+1)**2*X[1](n) for n in range(1, N))
ok_Ij = all(n*n*math.prod(n+i for i in range(2, j))*X[0](n) == (n+j)*X[j](n) for j in range(2, m+1) for n in range(1, N))
print(f"m={m}: D S_m = M^{a_} (M+1)^{b0} B; chain identities (I1)-(I{m}) with polynomial cofactors: derived symbolically from the recurrence;"
      f" numeric check (M<{N}): relation {ok_rel}, I1 {ok_I1}, Ij {ok_Ij}")
assert ok_rel and ok_I1 and ok_Ij

Tf = lambda n: 5*(n+1)**2*math.prod(n+i for i in range(2, m+1))
c = 1
for n in range(2 if EVEN else 1, N, 2 if EVEN else 1):
    t = Tf(n); b = X[0](n); need = t//math.gcd(t, b); c = c*need//math.gcd(c, need)
if c_given is not None:
    assert c_given % c == 0, f"c={c_given} is smaller than the numerically sharp constant {c}"
    c = c_given
print(f"target: T | {c} B  (T = 5 (M+1)^2 prod_(j=2..{m}) (M+j)), i.e. M^{a_} (M+1)^{b0+2} | {c} S_{m}(M)"
      + ("  [even M only]" if EVEN else "") + f";  {c} = {sp.factorint(c)}")


def ilist(e):
    p = sp.Poly(e, M); d = p.degree(); cs = [0]*(d+1)
    for (k,), v in zip(p.monoms(), p.coeffs()): assert v.is_integer, "non-integer coefficient"; cs[k] = int(v)
    return cs


AL = {j: ilist(coef[j][0]) for j in coef}; BE = {j: ilist(coef[j][1]) for j in coef}


def horner(cs, x, mod):
    r = 0
    for v in reversed(cs): r = (r*x + v) % mod
    return r


def vp(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0: n //= p; v += 1
    return v


def primes_upto(n):
    return [q for q in range(2, n+1) if all(q % d for d in range(2, int(q**0.5)+1))]


small = sorted(set(primes_upto(m)) | {5} | set(sp.factorint(c).keys()))


def lucas_rel(nmod, e, p, Amod):
    """Return (lam, mu) with lam*A_n = mu*A_{n+1} (mod p) valid for all n = nmod (mod p^e), from the Lucas congruence;
    (0,0) if nothing is known.  nmod is known mod p^e, i.e. the e lowest base-p digits of n."""
    if p == 2: return (1, 1)          # all A_n are odd
    if p in GEOM: return (GEOM[p], 1)  # A_{n+1} = rho A_n (mod p) for all n (induction from Lucas; p=5: rho=3, Lean two_A_modEq)
    if e == 0: return (0, 0)
    b = nmod % p
    if b < p-1:                       # n = (a, b), n+1 = (a, b+1): A_n = A_a A_b, A_{n+1} = A_a A_{b+1}
        return (Amod[b+1] % p, Amod[b] % p)     # A_{b+1} A_n = A_b A_{n+1}  (both sides = A_a A_b A_{b+1})
    lam, mu = lucas_rel(nmod // p, e-1, p, Amod)   # n = (a, p-1): A_n = A_a A_{p-1}; n+1 = (a+1, 0): A_{n+1} = A_{a+1}
    if (lam, mu) == (0, 0): return (0, 0)
    return (lam % p, (mu*Amod[p-1]) % p)       # lam A_a = mu A_{a+1}  =>  lam A_n = mu A_{p-1} A_{n+1}


def class_bound(j, r, e, p, E):
    """Provable lower bound for v_p(X_j) on the class M = r (mod p^e), capped at E."""
    q = p**e; QE = p**E; al, be = AL[j], BE[j]

    def cw(cs):
        v = E
        for t in range(p**(E-e)):
            v = min(v, vp(horner(cs, r + q*t, QE), p))
            if v == 0: break
        return v
    best = min(cw(al), cw(be)); how = 'poly'
    nmod = (r + j - 1) % q
    lam, mu = lucas_rel(nmod, e, p, Amodp[p])
    if lam % p:
        cc = (mu*pow(lam, -1, p)) % p
        L = max(len(al), len(be)); al2 = al + [0]*(L-len(al)); be2 = be + [0]*(L-len(be))
        comb_ = [x + cc*y for x, y in zip(al2, be2)]
        b2 = min(cw(comb_), cw(be) + 1)
        if b2 > best: best, how = b2, f'lucas A_n={cc}A_(n+1)'
    elif mu % p:
        b2 = min(cw(al) + 1, cw(be))
        if b2 > best: best, how = b2, 'lucas p|A_(n+1)'
    return best, how


Amodp = {p: [A(n) % p for n in range(p)] for p in small}
# "geometric" primes: A_b = rho^b (mod p) for 0 <= b <= p-1 with rho != 0; then Lucas + induction give A_{n+1} = rho A_n for all n
GEOM = {}
for p in small:
    if p == 2: continue
    rho = Amodp[p][1] % p
    if rho and all(Amodp[p][b] % p == pow(rho, b, p) for b in range(p)): GEOM[p] = rho
print(f"  Lucas input: odd primes {[p for p in small if p > 2]}; geometric mod p (A_n = rho^n): {GEOM}; p=2: all A_n odd")
report = {}
for p in small:
    e = 1
    while p**e <= m: e += 1
    done = False
    while not done and e <= MAXE and p**e <= 4000:
        q = p**e; E = e + EXTRA; fails = []; cert = []
        vc = vp(c, p)
        for r in range(q):
            if EVEN and p == 2 and r % 2: continue
            val = {}; i0 = None
            for i in range(0, m+1):
                if (r+i) % q == 0: i0 = i; val[i] = None
                else: val[i] = vp((r+i) % q, p)
            t0 = (1 if p == 5 else 0) + 2*(val[1] or 0) + sum(val[i] or 0 for i in range(2, m+1))
            t1 = 2 if i0 == 1 else (1 if (i0 is not None and i0 >= 2) else 0)
            cands = []
            for j in range(0, m+1):
                lb, how = class_bound(j, r, e, p, E)
                if j == 0: b0_, b1_ = lb, 0
                elif j == 1:
                    b0_ = lb + 2*(val[1] or 0) - 2*(val[0] or 0); b1_ = (2 if i0 == 1 else 0) - (2 if i0 == 0 else 0)
                else:
                    b0_ = lb + (val[j] or 0) - 2*(val[0] or 0) - sum(val[i] or 0 for i in range(2, j))
                    b1_ = (1 if i0 == j else 0) - (2 if i0 == 0 else 0) - (1 if (i0 is not None and 2 <= i0 < j) else 0)
                cands.append((j, b0_, b1_, lb, how))
            vs = [0] if i0 is None else list(range(e, e + 80))

            def good(cand):
                j, b0_, b1_, lb, how = cand
                return all(b0_ + b1_*v + vc >= t0 + t1*v for v in vs) and (i0 is None or b1_ >= t1)
            wit = next((cd for cd in cands if good(cd)), None)
            if wit is not None:
                cert.append((r, (wit[0], wit[3], wit[4])))
            else:
                fails.append((r, t0, t1, cands))
        if not fails: done = True
        else: e += 1
    report[p] = (e if done else None, cert if done else None, fails)
    if done:
        kinds = {}
        for r, w in cert:
            key = 'poly' if w[2] == 'poly' else 'lucas'
            kinds[key] = kinds.get(key, 0) + 1
        print(f"  p={p}: proved on all {len(cert)} classes mod {p}^{e} (witness kinds: {kinds})")
    else:
        print(f"  p={p}: FAILED (tried up to e={e-1}); {len(fails)} failing classes mod {p}^{e-1}, e.g.:")
        for r, t0, t1, cands in fails[:4]:
            print(f"     M = {r} mod {p**(e-1)}: need v_p(B) >= {t0} + {t1} v - {vp(c, p)};  bounds: " + "; ".join(
                f"j={j}: {b0_}{'+%dv' % b1_ if b1_ else ''} (v_p(X_{j})>={lb} {how})" for j, b0_, b1_, lb, how in cands))
print(f"  primes p > {m}, p != 5: p divides at most one of M+1..M+{m} and never both M and M+j (j<={m}); (I_j) gives v_p(B) >= v_p(T) directly.")
allok = all(report[p][0] is not None for p in small)
print(("PROVED" if allok else "NOT PROVED") + f": T | {c} B for " + ("even" if EVEN else "all") + f" M  =>  M^{a_} (M+1)^{b0+2} | {c} S_{m}(M)")
if '--check' in sys.argv:
    # independent consistency check of every certified lower bound against actual values (guards against bugs in the fact code)
    NC = 700; AsC = [A(n) for n in range(NC + m + 3)]

    def hz(cs, x):
        r = 0
        for v in reversed(cs): r = r*x + v
        return r
    XC = {j: (lambda n, j=j: hz(AL[j], n)*AsC[n+j] + hz(BE[j], n)*AsC[n+j-1]) for j in range(0, m+1)}
    bad = 0
    for p in small:
        e, cert, _ = report[p]
        if cert is None: continue
        q = p**e
        for r, (j, lb, how) in cert:
            for n in range(r if r else q, NC, q):
                if vp(XC[j](n), p) < lb: bad += 1; print(f"  CHECK FAILED: p={p} M={n} (class {r} mod {q}) j={j}: v_p(X_j)={vp(XC[j](n), p)} < {lb}")
    fin = all((c*S(m, n)) % (n**a_*(n+1)**(b0+2)) == 0 for n in range(2 if EVEN else 1, 400, 2 if EVEN else 1))
    print(f"  check: certified bounds vs actual values for M<{NC}: {'OK' if bad == 0 else str(bad) + ' FAILURES'}; final divisibility M<400: {fin}")
if '--cert' in sys.argv:
    for p in small:
        e, cert, _ = report[p]
        if cert is None: continue
        print(f"\n== certificate p={p}, classes mod {p}^{e}")
        for r, w in cert:
            print(f"  M={r}: j={w[0]}, v_p(X_{w[0]})>={w[1]} [{w[2]}]")
