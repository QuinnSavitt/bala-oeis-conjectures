"""Generate NTLab/Bala357559Val{m}.lean: a Lean 4 proof of  M^a (M+1)^{b0+2} | c S_m(M)  from the
valuation certificate of a357559_valuation_prover.py (same class analysis, re-implemented here so that
each class records the exact facts used).

Usage: python a357559_lean_valglue_gen.py m [--E k] [--out path]
Needs data/a357559_pipeline_m{m}.txt (contiguity relation) and, for the final theorem, a Lean proof of the
contiguity relation `contig{m}` (exists for m <= 5; otherwise the final theorem takes it as a hypothesis).
"""
import sys, re, math
from math import comb
from fractions import Fraction
import sympy as sp

args = [a for a in sys.argv[1:] if not a.startswith('--') and sys.argv[sys.argv.index(a) - 1] not in ('--E', '--out')]
m = int(args[0])
EXTRA = int(sys.argv[sys.argv.index('--E') + 1]) if '--E' in sys.argv else 4
OUT = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else f"lean/NTLab/Bala357559Val{m}.lean"
M = sp.symbols('M'); x = sp.symbols('x'); u = sp.symbols('u')
txt = open(f"data/a357559_pipeline_m{m}.txt").read()
D = sp.sympify(re.search(r"D = (.*)", txt).group(1)); P = sp.sympify(re.search(r"P = (.*)", txt).group(1)); Q = sp.sympify(re.search(r"Q = (.*)", txt).group(1))
rec = lambda n: 11*n**2 + 11*n + 3
g = sp.gcd(sp.Poly(P, M), sp.Poly(Q, M)).as_expr(); Pp, Qp = sp.expand(sp.cancel(P/g)), sp.expand(sp.cancel(Q/g))
gf = sp.factor_list(g)[1]; a_exp = dict((str(f), e) for f, e in gf)
a_, b0 = a_exp.get('M', 0), a_exp.get('M + 1', 0)
assert sp.expand(D - 5*sp.prod([M + j for j in range(2, m + 1)])) == 0
assert sp.expand(g - M**a_*(M+1)**b0) == 0
assert m >= 5, "the large-prime argument below assumes m >= 5 (so p > m implies p != 5)"

# ---------------- chain identities ----------------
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
    assert al.is_polynomial(M) and be.is_polynomial(M)
    coef[j] = (sp.expand(al), sp.expand(be))

# linear_combination coefficients: L_j B - (M+j) X_j = sum lam_i h_i,  h_i = recurrence at n = M+i
asym = sp.symbols(f'a0:{m+3}')   # asym[k] = A_{M-1+k}
h = [(M+i+1)**2*asym[i+2] - rec(M+i)*asym[i+1] - (M+i)**2*asym[i] for i in range(m)]
Bexpr = Pp*asym[1] + Qp*asym[0]
def Lpoly(j):
    return M**2 if j == 1 else M**2*sp.prod([M+i for i in range(2, j)])
def rhs_factor(j):
    return (M+1)**2 if j == 1 else (M+j)
lam_coeffs = {}
for j in range(1, m+1):
    Xj = coef[j][0]*asym[j+1] + coef[j][1]*asym[j]
    goal = sp.expand(Lpoly(j)*Bexpr - rhs_factor(j)*Xj)
    lam = sp.symbols(f'l0:{j}')
    expr = sp.expand(goal - sum(l*h[i] for l, i in zip(lam, range(j))))
    eqs = [expr.coeff(ai) for ai in asym[:j+2]]
    sol = sp.solve(eqs, lam, dict=True); assert len(sol) == 1, (j, sol)
    out = [sp.expand(sol[0][l]) for l in lam]
    assert sp.expand(goal - sum(o*h[i] for o, i in zip(out, range(j)))) == 0
    lam_coeffs[j] = out

# ---------------- numerics ----------------
def A(n): return sum((-1)**(n+jj)*comb(n, jj)*comb(n+jj, jj)**2 for jj in range(n+1))
def S(mm, n): return sum((-1)**(n+jj)*jj**mm*comb(n, jj)*comb(n+jj, jj)**2 for jj in range(n+1))
N = 200; As = [A(n) for n in range(N+m+3)]
ev = lambda e, n: int(e.subs(M, n))
X = {j: (lambda n, j=j: ev(coef[j][0], n)*As[n+j] + ev(coef[j][1], n)*As[n+j-1]) for j in range(0, m+1)}
assert all(ev(D, n)*S(m, n) == n**a_*(n+1)**b0*X[0](n) for n in range(1, 40))
assert all(n*n*X[0](n) == (n+1)**2*X[1](n) for n in range(1, N))
assert all(n*n*math.prod(n+i for i in range(2, j))*X[0](n) == (n+j)*X[j](n) for j in range(2, m+1) for n in range(1, N))
Tf = lambda n: 5*(n+1)**2*math.prod(n+i for i in range(2, m+1))
def sharp_c(even):
    c = 1
    for n in range(2 if even else 1, N, 2 if even else 1):
        t = Tf(n); b = X[0](n); need = t//math.gcd(t, b); c = c*need//math.gcd(c, need)
    return c
c_all, c_even = sharp_c(False), sharp_c(True)
print(f"c_all={c_all} c_even={c_even} a={a_}", file=sys.stderr)
assert c_all % c_even == 0
print(f"m={m}: a={a_}, b0={b0}, c_all={c_all}, c_even={c_even}", file=sys.stderr)

def ilist(e):
    p = sp.Poly(e, M); d = p.degree(); cs = [0]*(d+1)
    for (k,), v in zip(p.monoms(), p.coeffs()): cs[k] = int(v)
    return cs
AL = {j: ilist(coef[j][0]) for j in coef}; BE = {j: ilist(coef[j][1]) for j in coef}
def horner(cs, xx, mod):
    r = 0
    for v in reversed(cs): r = (r*xx + v) % mod
    return r
def vp(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
def primes_upto(n): return [q for q in range(2, n+1) if all(q % d for d in range(2, int(q**0.5)+1))]
small = sorted(set(primes_upto(m)) | {5} | set(sp.factorint(c_all).keys()))
Amodp = {p: [A(n) % p for n in range(p)] for p in small}
GEOM = {}
for p in small:
    if p == 2: continue
    rho = Amodp[p][1] % p
    if rho and all(Amodp[p][b] % p == pow(rho, b, p) for b in range(p)): GEOM[p] = rho
assert set(GEOM.keys()) <= {5}, GEOM   # Lean has two_A_modEq only for p = 5

def cw(cs, r, e, p, E):
    """min v_p(f(M)) over the class M = r mod p^e, capped at E."""
    q = p**e; QE = p**E; v = E
    for t in range(p**(E-e)):
        v = min(v, vp(horner(cs, r + q*t, QE), p))
        if v == 0: break
    return v

def lucas_rel(nmod, e, p):
    """(lam, mu) with lam*A_n = mu*A_{n+1} (mod p) for n = nmod mod p^e, from Lucas digits; (0,0) if unknown."""
    if p == 2: return (1, 1)
    if p in GEOM: return (GEOM[p], 1)
    if e == 0: return (0, 0)
    b = nmod % p
    if b < p-1: return (Amodp[p][b+1] % p, Amodp[p][b] % p)
    lam, mu = lucas_rel(nmod // p, e-1, p)
    if (lam, mu) == (0, 0): return (0, 0)
    return (lam % p, (mu*Amodp[p][p-1]) % p)

def class_bounds(j, r, e, p, E):
    """All provable lower bounds for v_p(X_j) on the class, as (bound, kind, data)."""
    al, be = AL[j], BE[j]; la, lb = cw(al, r, e, p, E), cw(be, r, e, p, E)
    res = [(min(la, lb), 'poly', (la, lb))]
    nmod = (r + j - 1) % (p**e)   # n = M + j - 1 (class r = 0 is represented by M = p^e w + p^e in Lean)
    lam, mu = lucas_rel(nmod, e, p)
    if lam % p:
        kappa = (mu*pow(lam, -1, p)) % p
        L = max(len(al), len(be)); al2 = al + [0]*(L-len(al)); be2 = be + [0]*(L-len(be))
        comb_ = [xx + kappa*yy for xx, yy in zip(al2, be2)]
        lc = cw(comb_, r, e, p, E); res.append((min(lc, lb + 1), 'lucas', (kappa, lc, lb)))
    elif mu % p:
        res.append((min(la + 1, lb), 'lucasA', (la, lb)))
    return res

def analyse(p, even):
    """Return (e, cert) with cert = list of (r, j, bound, kind, data) over classes mod p^e, or None."""
    e = 1
    while p**e <= m: e += 1
    vc = vp(c_even if even else c_all, p)
    while e <= 11 and p**e <= 4000:
        q = p**e; E = e + EXTRA; cert = []; fail = False
        for r in range(q):
            if even and p == 2 and r % 2: continue
            val = {}; i0 = None
            for i in range(0, m+1):
                if (r+i) % q == 0: i0 = i; val[i] = None
                else: val[i] = vp((r+i) % q, p)
            t0 = (1 if p == 5 else 0) + 2*(val[1] or 0) + sum(val[i] or 0 for i in range(2, m+1))
            t1 = 2 if i0 == 1 else (1 if (i0 is not None and i0 >= 2) else 0)
            vs = [0] if i0 is None else list(range(e, e + 80))
            found = None
            cands = []
            for j in range(0, m+1):
                for lb, kind, data in class_bounds(j, r, e, p, E):
                    if j == 0: b0_, b1_ = lb, 0
                    elif j == 1:
                        b0_ = lb + 2*(val[1] or 0) - 2*(val[0] or 0); b1_ = (2 if i0 == 1 else 0) - (2 if i0 == 0 else 0)
                    else:
                        b0_ = lb + (val[j] or 0) - 2*(val[0] or 0) - sum(val[i] or 0 for i in range(2, j))
                        b1_ = (1 if i0 == j else 0) - (2 if i0 == 0 else 0) - (1 if (i0 is not None and 2 <= i0 < j) else 0)
                    good = all(b0_ + b1_*v + vc >= t0 + t1*v for v in vs) and (i0 is None or b1_ >= t1)
                    if good: cands.append((j, lb, kind, data))
            # preference: poly first (smallest bound), then lucas
            order = {'poly': 0, 'lucas': 1, 'lucasA': 1}
            cands.sort(key=lambda c: (order[c[2]], c[1], c[0]))
            if not cands: fail = True; break
            j, lb, kind, data = cands[0]
            cert.append((r, i0, j, lb, kind, data))
        if not fail: return e, cert
        e += 1
    return None, None

certs = {}
for even in (False, True):
    for p in small:
        e, cert = analyse(p, even)
        assert cert is not None, f"prover failed for p={p}, even={even}"
        certs[(p, even)] = (e, cert)
        print(f"  {'even' if even else 'all '} p={p}: {len(cert)} classes mod {p}^{e}", file=sys.stderr)

# ---------------- Lean emission ----------------
def lp(e, var, name):
    """Lean string of a sympy polynomial in var, with var printed as name."""
    e = sp.expand(e)
    s = sp.sstr(e.subs(var, sp.Symbol(name)))
    return s.replace('**', '^')

out = []
W = out.append
import os
contig_exists = os.path.exists(f"lean/NTLab/Bala357559Contig{m}.lean")
W(f"""import NTLab.Apery
import NTLab.Bala357559Rec
import NTLab.Bala357559Lucas
import NTLab.AperyOdd
import NTLab.ValGlue
{'import NTLab.Bala357559Contig' + str(m) if contig_exists else ''}

/-!
# Bala A357559 family, moment `m = {m}`: valuation-style arithmetic glue (machine generated)

Generated by `scripts/a357559_lean_valglue_gen.py {m}` from the certificate of
`scripts/a357559_valuation_prover.py` (method: `papers/a357559/a357559.tex`).
Statement: `M^{a_} (M+1)^{b0+2} ∣ {c_all} S_{m}(M)` for all `M ≥ 1`, and `∣ {c_even} S_{m}(M)` for even `M`.
Method: `T ∣ c X0` with `T = 5 (M+1)^2 ∏_(j=2..{m}) (M+j)`, `X0 = B = P A_M + Q A_(M-1)`, proved prime by prime
through `padicValInt` inequalities; each residue class of `M` modulo a small prime power has one chain identity
`(I_j)` and one lower bound `p^ℓ ∣ X_j` (polynomial congruences, the Lucas congruence, or parity of the Apéry numbers).
-/

set_option maxErrors 1000

open Apery

namespace Bala357559Val{m}
""")
# polynomial defs
for j in range(0, m+1):
    W(f"def a{j} (x : ℤ) : ℤ := {lp(coef[j][0], M, 'x')}")
    W(f"def b{j} (x : ℤ) : ℤ := {lp(coef[j][1], M, 'x')}")
W("")
def idx(j):
    """Lean index string for A_{M+j}, j >= -1."""
    if j == -1: return "M - 1"
    if j == 0: return "M"
    return f"M + {j}"
W("/-- `X0 = B`, `X j = a_j A_(M+j) + b_j A_(M+j-1)`. -/")
for j in range(0, m+1):
    W(f"def X{j} (M : ℕ) : ℤ := a{j} M * Apery.A ({idx(j)}) + b{j} M * Apery.A ({idx(j-1)})")
Tstr = "5 * ((M : ℤ) + 1) ^ 2" + "".join(f" * ((M : ℤ) + {i})" for i in range(2, m+1))
W(f"def T (M : ℕ) : ℤ := {Tstr}")
W("""
theorem recS (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * Apery.A (n + 2)
      = (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * Apery.A (n + 1)
        + ((n : ℤ) + 1) ^ 2 * Apery.A n := by
  have h := apery_rec (n + 1) (by omega)
  rw [show n + 1 + 1 = n + 2 by omega, Nat.add_sub_cancel] at h
  push_cast at h
  linear_combination h
""")
def Lstr(j):
    if j == 1: return "(M : ℤ) ^ 2"
    return "(M : ℤ) ^ 2" + "".join(f" * ((M : ℤ) + {i})" for i in range(2, j))
def Rstr(j):
    return "((M : ℤ) + 1) ^ 2" if j == 1 else f"((M : ℤ) + {j})"
unf = "unfold " + " ".join([f"X{j}" for j in range(0, m+1)] + [f"a{j} b{j}" for j in range(0, m+1)])
for j in range(1, m+1):
    W(f"theorem I{j} (M : ℕ) (hM : 1 ≤ M) : {Lstr(j)} * X0 M = {Rstr(j)} * X{j} M := by")
    W("  have h0 := apery_rec M hM")
    for i in range(1, j):
        if i == 1: W("  have h1 := recS M")
        else:
            W(f"  have h{i} := recS (M + {i-1})")
            W(f"  rw [show M + {i-1} + 2 = M + {i+1} by omega, show M + {i-1} + 1 = M + {i} by omega] at h{i}")
            W(f"  push_cast at h{i}")
    W(f"  unfold X0 X{j} a0 b0 a{j} b{j}")
    terms = " + ".join(f"({lp(lam_coeffs[j][i], M, '(M:ℤ)')}) * h{i}" for i in range(j))
    W(f"  linear_combination {terms}")
    W("")
# nonzero lemmas
for j in range(1, m+1):
    W(f"theorem X{j}_ne (M : ℕ) (hM : 1 ≤ M) (hB : X0 M ≠ 0) : X{j} M ≠ 0 := by")
    W("  intro h")
    W(f"  have hI := I{j} M hM")
    W("  rw [h, mul_zero] at hI")
    W("  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM")
    W(f"  exact mul_ne_zero (by positivity) hB hI")
    W("")
# valuation of T
Tsum = "padicValInt p 5 + 2 * padicValInt p ((M : ℤ) + 1)" + "".join(f" + padicValInt p ((M : ℤ) + {i})" for i in range(2, m+1))
W(f"theorem val_T (p : ℕ) [Fact p.Prime] (M : ℕ) : padicValInt p (T M) = {Tsum} := by")
W("  unfold T")
# products: ((((5 * (M+1)^2) * (M+2)) * (M+3)) ...)
rws = []
cur = "5 * ((M : ℤ) + 1) ^ 2"
parts = [cur] + [f"((M : ℤ) + {i})" for i in range(2, m+1)]
prefix = parts[0]
for i in range(2, m+1):
    rws.append((prefix, f"((M : ℤ) + {i})"))
    prefix = prefix + f" * ((M : ℤ) + {i})"
rws.reverse()
for a, b in rws:
    W(f"  rw [ValGlue.val_mul (a := {a}) (b := {b}) (by positivity) (by positivity)]")
W("  rw [ValGlue.val_mul (a := 5) (b := ((M : ℤ) + 1) ^ 2) (by norm_num) (by positivity)]")
W("  rw [ValGlue.val_sq (by positivity)]")
W("")
# valuation of identities
def vL(j):
    if j == 1: return "2 * padicValInt p (M : ℤ)"
    return "2 * padicValInt p (M : ℤ)" + "".join(f" + padicValInt p ((M : ℤ) + {i})" for i in range(2, j))
def vR(j):
    return "2 * padicValInt p ((M : ℤ) + 1)" if j == 1 else f"padicValInt p ((M : ℤ) + {j})"
for j in range(1, m+1):
    W(f"theorem val_I{j} (p : ℕ) [Fact p.Prime] (M : ℕ) (hM : 1 ≤ M) (hB : X0 M ≠ 0) :")
    W(f"    {vL(j)} + padicValInt p (X0 M) = {vR(j)} + padicValInt p (X{j} M) := by")
    W(f"  have hX : X{j} M ≠ 0 := X{j}_ne M hM hB")
    W("  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM")
    W(f"  have h := congrArg (padicValInt p) (I{j} M hM)")
    W(f"  rw [ValGlue.val_mul (a := {Lstr(j)}) (b := X0 M) (by positivity) hB] at h")
    W(f"  rw [ValGlue.val_mul (a := {Rstr(j)}) (b := X{j} M) (by positivity) hX] at h")
    # split L
    pre = "(M : ℤ) ^ 2"
    sub = []
    for i in range(2, j):
        sub.append((pre, f"((M : ℤ) + {i})")); pre = pre + f" * ((M : ℤ) + {i})"
    for a, b in reversed(sub):
        W(f"  rw [ValGlue.val_mul (a := {a}) (b := {b}) (by positivity) (by positivity)] at h")
    W("  rw [ValGlue.val_sq (by positivity)] at h")
    if j == 1: W("  rw [ValGlue.val_sq (by positivity)] at h")
    W("  omega")
    W("")

# ---------------- facts on classes ----------------
fact_names = {}   # (p, rr, j, bound, kind) -> lemma name
poly_names = {}
def class_rep(r, q):
    return r if r >= 1 else q
def Mexpr(q, rr):
    return f"{q} * w + {rr}"
def quot_poly(cs, qq, rr, pl):
    """polynomial f(qq*u + rr)/pl in u as sympy, asserting exact divisibility."""
    f = sum(c*(qq*u + rr)**k for k, c in enumerate(cs))
    f = sp.Poly(sp.expand(f), u)
    co = [int(c) for c in f.all_coeffs()]
    assert all(c % pl == 0 for c in co), "not exactly divisible"
    return sum((c//pl)*u**(len(co)-1-i) for i, c in enumerate(co))
def emit_poly_fact(cs, name_expr, p, e, rr, ell, q, unf):
    """Lemma: (p^ell : ℤ) ∣ name_expr evaluated at ((q*w+rr : ℕ) : ℤ), for all w.  name_expr is a Lean expression
    in the variable `x` for the polynomial with integer coefficient list cs (already including combination)."""
    key = (tuple(cs), p, rr, ell, q)
    if key in poly_names: return poly_names[key]
    nm = f"pf_{len(poly_names)}"
    poly_names[key] = nm
    pl = p**ell
    k = max(0, ell - e)
    W(f"theorem {nm} (w : ℕ) : ({pl} : ℤ) ∣ {name_expr(f'((({q} * w + {rr} : ℕ) : ℤ))')} := by")
    if k == 0:
        qp = quot_poly(cs, q, rr, pl)
        W(f"  push_cast")
        W(f"  exact ⟨{lp(qp, u, '(w:ℤ)')}, by {unf}; ring⟩")
    else:
        pk = p**k
        W(f"  obtain ⟨u, s, hs, rfl⟩ : ∃ u s, s < {pk} ∧ w = {pk} * u + s :=")
        W(f"    ⟨w / {pk}, w % {pk}, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod w {pk}).symm⟩")
        W(f"  interval_cases s")
        for s in range(pk):
            qp = quot_poly(cs, q*pk, q*s + rr, pl)
            W(f"  · push_cast")
            W(f"    exact ⟨{lp(qp, u, '(u:ℤ)')}, by {unf}; ring⟩")
    W("")
    return nm

def comb_list(j, kappa):
    al, be = AL[j], BE[j]; L = max(len(al), len(be))
    return [xx + kappa*yy for xx, yy in zip(al + [0]*(L-len(al)), be + [0]*(L-len(be)))]

rel_names = {}
def emit_rel(p, e, q, rr, j):
    """Lemma giving (p:ℤ) ∣ A n - κ A (n+1)  (kind lucas) or (p:ℤ) ∣ A (n+1) (kind lucasA), n = M+j-1 on the class.
    Returns (name, kappa or None).  Index strings are exactly those appearing in X_j after subst M := q*w+rr."""
    key = (p, rr, j)
    if key in rel_names: return rel_names[key]
    nm = f"rel_{len(rel_names)}"
    Mx = Mexpr(q, rr)
    In1 = idx(j).replace("M", Mx) if j > 0 else Mx           # A_{M+j}
    In = idx(j-1).replace("M", Mx)                              # A_{M+j-1}
    nval = rr + j - 1                                           # n = q*w + nval  (nval >= 0 since rr >= 1)
    assert nval >= 0
    nmod = nval % q
    lam, mu = lucas_rel(nmod, e, p)
    if p == 2:
        W(f"theorem {nm} (w : ℕ) : (2 : ℤ) ∣ Apery.A ({In}) - 1 * Apery.A ({In1}) := by")
        W(f"  have h := (Apery.A_modEq_two ({q} * w + {nval})).symm.dvd")
        W(f"  rw [show {q} * w + {nval} + 1 = {In1} by omega, show {q} * w + {nval} = {In} by omega] at h")
        W(f"  obtain ⟨u, hu⟩ := h")
        W(f"  exact ⟨u, by linear_combination hu⟩")
        W(""); rel_names[key] = (nm, 1); return rel_names[key]
    if p == 5:
        W(f"theorem {nm} (w : ℕ) : (5 : ℤ) ∣ Apery.A ({In}) - 2 * Apery.A ({In1}) := by")
        W(f"  have h := Apery.two_A_modEq apery_rec ({q} * w + {nval} + 1) (by omega)")
        W(f"  rw [Nat.add_sub_cancel, show {q} * w + {nval} + 1 = {In1} by omega, show {q} * w + {nval} = {In} by omega] at h")
        W(f"  obtain ⟨u, hu⟩ := h.dvd")
        W(f"  exact ⟨u, by linear_combination hu⟩")
        W(""); rel_names[key] = (nm, 2); return rel_names[key]
    # general odd prime: recursive Lucas digits.  Build a proof of  (p:ℤ) ∣ LAM * A n - MU * A (n+1)  with integer LAM, MU.
    lines = []
    def build(nexpr, nconst, ee, depth):
        """nexpr: Lean ℕ expression for n = q' * w + nconst with q' = p^ee.  Returns (LAM, MU, hypname)."""
        qq = p**ee
        b = nconst % p
        aconst = nconst // p; aexpr = f"{qq // p} * w + {aconst}" if qq // p > 1 else f"w + {aconst}"
        hn = f"hr{depth}"
        if b < p - 1:
            vb, vb1 = A(b), A(b+1)
            lines.append(f"  have {hn}a := Apery.A_lucas {p} (by norm_num) ({aexpr}) {b} (by norm_num)")
            lines.append(f"  have {hn}b := Apery.A_lucas {p} (by norm_num) ({aexpr}) {b+1} (by norm_num)")
            lines.append(f"  rw [show {p} * ({aexpr}) + {b} = {nexpr} by omega] at {hn}a")
            lines.append(f"  rw [show {p} * ({aexpr}) + {b+1} = {nexpr} + 1 by omega] at {hn}b")
            lines.append(f"  rw [show Apery.A {b} = {vb} by decide] at {hn}a")
            lines.append(f"  rw [show Apery.A {b+1} = {vb1} by decide] at {hn}b")
            lines.append(f"  obtain ⟨{hn}u1, {hn}e1⟩ := {hn}a.dvd")
            lines.append(f"  obtain ⟨{hn}u2, {hn}e2⟩ := {hn}b.dvd")
            # p | vb1 * A n - vb * A(n+1):  = -(vb1) * (A a * vb - A n) + vb * (A a * vb1 - A(n+1))
            lines.append(f"  have {hn} : ({p} : ℤ) ∣ {vb1} * Apery.A ({nexpr}) - {vb} * Apery.A ({nexpr} + 1) :=")
            lines.append(f"    ⟨-({vb1}) * {hn}u1 + {vb} * {hn}u2, by linear_combination (-({vb1} : ℤ)) * {hn}e1 + ({vb} : ℤ) * {hn}e2⟩")
            return vb1, vb, hn
        else:
            assert ee >= 2, "Lucas digit p-1 with no further digits known"
            v = A(p-1)
            LAM, MU, hrec = build(aexpr, aconst, ee - 1, depth + 1)
            lines.append(f"  have {hn}a := Apery.A_lucas {p} (by norm_num) ({aexpr}) {p-1} (by norm_num)")
            lines.append(f"  have {hn}b := Apery.A_lucas {p} (by norm_num) ({aexpr} + 1) 0 (by norm_num)")
            lines.append(f"  rw [show {p} * ({aexpr}) + {p-1} = {nexpr} by omega] at {hn}a")
            lines.append(f"  rw [show {p} * ({aexpr} + 1) + 0 = {nexpr} + 1 by omega] at {hn}b")
            lines.append(f"  rw [show Apery.A {p-1} = {v} by decide] at {hn}a")
            lines.append(f"  rw [show Apery.A 0 = 1 by decide, mul_one] at {hn}b")
            lines.append(f"  obtain ⟨{hn}u1, {hn}e1⟩ := {hn}a.dvd")
            lines.append(f"  obtain ⟨{hn}u2, {hn}e2⟩ := {hn}b.dvd")
            lines.append(f"  obtain ⟨{hn}u3, {hn}e3⟩ := {hrec}")
            # LAM A_n - MU v A_{n+1} = -LAM*(A a v - A n) + MU v (A(a+1) - A(n+1)) + v (LAM A a - MU A(a+1))
            lines.append(f"  have {hn} : ({p} : ℤ) ∣ {LAM} * Apery.A ({nexpr}) - {MU*v} * Apery.A ({nexpr} + 1) :=")
            lines.append(f"    ⟨-({LAM}) * {hn}u1 + {MU*v} * {hn}u2 + {v} * {hn}u3, by linear_combination (-({LAM} : ℤ)) * {hn}e1 + ({MU*v} : ℤ) * {hn}e2 + ({v} : ℤ) * {hn}e3⟩")
            return LAM, MU*v, hn
    nexpr0 = f"{q} * w + {nval}"
    LAM, MU, hfin = build(nexpr0, nval, e, 0)
    assert (LAM - lam) % p == 0 and (MU - mu) % p == 0
    if lam % p:
        kappa = (mu*pow(lam, -1, p)) % p
        linv = pow(LAM % p, -1, p)   # LAM * linv = 1 + p s ; linv * MU = kappa + p t
        s_ = (LAM*linv - 1)//p; t_ = (linv*MU - kappa)//p
        W(f"theorem {nm} (w : ℕ) : ({p} : ℤ) ∣ Apery.A ({In}) - {kappa} * Apery.A ({In1}) := by")
        for l in lines: W(l)
        W(f"  obtain ⟨u, hu⟩ := {hfin}")
        W(f"  rw [show {nexpr0} + 1 = {In1} by omega, show {nexpr0} = {In} by omega] at hu")
        # A n - kappa A(n+1) = linv*(LAM A n - MU A(n+1)) - p*(s A n - t A(n+1))
        W(f"  exact ⟨{linv} * u - ({s_} * Apery.A ({In}) - {t_} * Apery.A ({In1})), by linear_combination ({linv} : ℤ) * hu⟩")
        W(""); rel_names[key] = (nm, kappa); return rel_names[key]
    else:
        assert mu % p
        minv = pow(MU % p, -1, p); s_ = (MU*minv - 1)//p; t_ = (LAM*minv)//p if (LAM*minv) % p == 0 else None
        assert LAM % p == 0 and t_ is not None
        # A(n+1) = minv*(MU A(n+1) - LAM A n) + p*(s A(n+1) + t A n)... : minv*MU = 1 + p s, minv*LAM = p t
        W(f"theorem {nm} (w : ℕ) : ({p} : ℤ) ∣ Apery.A ({In1}) := by")
        for l in lines: W(l)
        W(f"  obtain ⟨u, hu⟩ := {hfin}")
        W(f"  rw [show {nexpr0} + 1 = {In1} by omega, show {nexpr0} = {In} by omega] at hu")
        W(f"  exact ⟨-({minv}) * u - ({s_} * Apery.A ({In1}) - {t_} * Apery.A ({In})), by linear_combination (-({minv} : ℤ)) * hu⟩")
        W(""); rel_names[key] = (nm, None); return rel_names[key]

def emit_fact(p, e, q, rr, j, bound, kind, data):
    key = (p, rr, j, bound, kind)
    if key in fact_names: return fact_names[key]
    nm = f"fact_{len(fact_names)}"
    fact_names[key] = nm
    pl = p**bound
    Mx = Mexpr(q, rr)
    In1 = idx(j).replace("M", Mx) if j > 0 else Mx
    In = idx(j-1).replace("M", Mx)
    def argA(a): return f"a{j} {a}"
    def argB(a): return f"b{j} {a}"
    if kind == 'poly':
        la, lb = data; assert min(la, lb) >= bound
        pa = emit_poly_fact(AL[j], argA, p, e, rr, bound, q, f'unfold a{j}')
        pb = emit_poly_fact(BE[j], argB, p, e, rr, bound, q, f'unfold b{j}')
        W(f"theorem {nm} (w M : ℕ) (hM : M = {Mx}) : ({pl} : ℤ) ∣ X{j} M := by")
        W("  subst hM")
        W(f"  unfold X{j}")
        W(f"  exact dvd_add (dvd_mul_of_dvd_left ({pa} w) _) (dvd_mul_of_dvd_left ({pb} w) _)")
    elif kind == 'lucas':
        kappa, lc, lb = data; assert min(lc, lb + 1) >= bound
        rel, kap = emit_rel(p, e, q, rr, j); assert kap == kappa
        pc = emit_poly_fact(comb_list(j, kappa), lambda a: f"a{j} {a} + {kappa} * b{j} {a}", p, e, rr, bound, q, f'unfold a{j} b{j}')
        pb = emit_poly_fact(BE[j], argB, p, e, rr, bound - 1, q, f'unfold b{j}') if bound >= 1 else None
        W(f"theorem {nm} (w M : ℕ) (hM : M = {Mx}) : ({pl} : ℤ) ∣ X{j} M := by")
        W("  subst hM")
        W(f"  obtain ⟨u, hu⟩ := {rel} w")
        W(f"  obtain ⟨a, ha⟩ := {pc} w")
        if bound >= 1:
            W(f"  obtain ⟨b, hb⟩ := {pb} w")
            W(f"  unfold X{j}")
            W(f"  exact ⟨a * Apery.A ({In1}) + b * u, by linear_combination (Apery.A ({In1})) * ha + (Apery.A ({In}) - {kappa} * Apery.A ({In1})) * hb + ({p**(bound-1)} : ℤ) * b * hu⟩")
        else:
            W(f"  exact one_dvd _")
    else:  # lucasA: p | A(n+1); bound <= min(la+1, lb)
        la, lb = data; assert min(la + 1, lb) >= bound
        rel, kap = emit_rel(p, e, q, rr, j); assert kap is None
        pa = emit_poly_fact(AL[j], argA, p, e, rr, bound - 1, q, f'unfold a{j}') if bound >= 1 else None
        pb = emit_poly_fact(BE[j], argB, p, e, rr, bound, q, f'unfold b{j}')
        W(f"theorem {nm} (w M : ℕ) (hM : M = {Mx}) : ({pl} : ℤ) ∣ X{j} M := by")
        W("  subst hM")
        if bound >= 1:
            W(f"  obtain ⟨u, hu⟩ := {rel} w")
            W(f"  obtain ⟨a, ha⟩ := {pa} w")
            W(f"  obtain ⟨b, hb⟩ := {pb} w")
            W(f"  unfold X{j}")
            W(f"  exact ⟨a * u + b * Apery.A ({In}), by linear_combination (Apery.A ({In1})) * ha + ({p**(bound-1)} : ℤ) * a * hu + (Apery.A ({In})) * hb⟩")
        else:
            W(f"  exact one_dvd _")
    W("")
    return nm

# ---------------- class lemmas ----------------
cls_names = {}
def emit_class(p, e, r, i0, j, bound, kind, data, vc):
    q = p**e; rr = class_rep(r, q)
    key = (p, rr, j, bound, kind, vc)
    if key in cls_names: return cls_names[key]
    nm = f"cls_{p}_{rr}_{vc}"
    cls_names[key] = nm
    fact = emit_fact(p, e, q, rr, j, bound, kind, data)
    Mx = Mexpr(q, rr)
    castM = f"(({Mx} : ℕ) : ℤ)"
    W(f"theorem {nm} (w M : ℕ) (hM : M = {Mx}) (hB : X0 M ≠ 0) :")
    W(f"    padicValInt {p} (T M) ≤ {vc} + padicValInt {p} (X0 M) := by")
    W("  subst hM")
    W(f"  have hM1 : 1 ≤ {Mx} := by omega")
    if j >= 1:
        W(f"  have hX : X{j} ({Mx}) ≠ 0 := X{j}_ne _ hM1 hB")
        W(f"  have hI := val_I{j} {p} ({Mx}) hM1 hB")
    W(f"  rw [val_T {p}]")
    v5 = 1 if p == 5 else 0
    W(f"  have v5 : padicValInt {p} 5 = {v5} := ValGlue.val_eq {v5} {p**v5} {p**(v5+1)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    for i in range(0, m+1):
        term = castM if i == 0 else f"({castM} + {i})"
        if i == i0:
            W(f"  have v{i} : {e} ≤ padicValInt {p} {term} := ValGlue.val_ge {e} {q} (by norm_num) (by omega) (by push_cast; omega)")
        else:
            t = vp((rr + i) % q, p)
            W(f"  have v{i} : padicValInt {p} {term} = {t} := ValGlue.val_eq {t} {p**t} {p**(t+1)} (by norm_num) (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)")
    hx = "hX" if j >= 1 else "hB"
    W(f"  have vX : {bound} ≤ padicValInt {p} (X{j} ({Mx})) := ValGlue.val_ge {bound} {p**bound} (by norm_num) {hx} (by exact_mod_cast {fact} w _ rfl)")
    W("  omega")
    W("")
    return nm

dispatch = {}
for even in (False, True):
    c = c_even if even else c_all
    for p in small:
        e, cert = certs[(p, even)]
        vc = vp(c, p)
        names = {}
        for (r, i0, j, bound, kind, data) in cert:
            names[r] = emit_class(p, e, r, i0, j, bound, kind, data, vc)
        dispatch[(p, even)] = (e, vc, names)

# per-prime dispatch lemmas
for even in (False, True):
    c = c_even if even else c_all
    for p in small:
        e, vc, names = dispatch[(p, even)]
        q = p**e
        nm = f"val_p{p}{'_even' if even else ''}"
        hev = " (hev : M % 2 = 0)" if even else ""
        W(f"theorem {nm} (M : ℕ) (hM : 1 ≤ M){hev} (hB : X0 M ≠ 0) : padicValInt {p} (T M) ≤ {vc} + padicValInt {p} (X0 M) := by")
        W(f"  obtain ⟨w, r, hr, hMeq⟩ : ∃ w r, r < {q} ∧ M = {q} * w + r :=")
        W(f"    ⟨M / {q}, M % {q}, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod M {q}).symm⟩")
        W("  interval_cases r")
        for r in range(q):
            if r in names:
                if r == 0: W(f"  · exact {names[r]} (w - 1) M (by omega) hB")
                else: W(f"  · exact {names[r]} w M hMeq hB")
            else:
                W(f"  · omega")
        W("")

# large primes
W(f"theorem val_large (p : ℕ) [Fact p.Prime] (hp : {m} < p) (M : ℕ) (hM : 1 ≤ M) (hB : X0 M ≠ 0) :")
W(f"    padicValInt p (T M) ≤ padicValInt p (X0 M) := by")
W("  rw [val_T p]")
W("  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM")
W("  have v5 : padicValInt p 5 = 0 := ValGlue.val_lit_zero p 5 (by norm_num) (by omega)")
def term(i): return "(M : ℤ)" if i == 0 else f"((M : ℤ) + {i})"
ind = "  "
for j in range(1, m+1):
    W(f"{ind}by_cases h{j} : (p : ℤ) ∣ (M : ℤ) + {j}")
    W(f"{ind}· have hI := val_I{j} p M hM hB")
    for i in range(0, m+1):
        if i == j: continue
        if i == 0:
            pr = f"ValGlue.not_dvd_near0 p (M : ℤ) {j} (by norm_num) (by omega) h{j}"
        elif i < j:
            pr = f"ValGlue.not_dvd_near p (M : ℤ) {i} {j} (by norm_num) (by omega) h{j}"
        else:
            pr = f"fun h => ValGlue.not_dvd_near p (M : ℤ) {j} {i} (by norm_num) (by omega) h h{j}"
        W(f"{ind}  have n{i} : padicValInt p {term(i)} = 0 := padicValInt.eq_zero_of_not_dvd ({pr})")
    W(f"{ind}  omega")
    ind += "  "
    if j < m: W(f"{ind[:-2]}· ")
# all not divisible
W(f"{ind[:-2]}· ")
for i in range(1, m+1):
    W(f"{ind}have n{i} : padicValInt p {term(i)} = 0 := padicValInt.eq_zero_of_not_dvd h{i}")
W(f"{ind}omega")
W("")

# T ∣ c X0
for even in (False, True):
    c = c_even if even else c_all
    nm = "T_dvd_even" if even else "T_dvd"
    hev = " (hev : M % 2 = 0)" if even else ""
    W(f"theorem {nm} (M : ℕ) (hM : 1 ≤ M){hev} : T M ∣ {c} * X0 M := by")
    W("  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM")
    W("  apply ValGlue.dvd_of_val_le _ _ (by unfold T; positivity)")
    W("  intro p hp")
    W("  by_cases hB : X0 M = 0")
    W("  · left; rw [hB]; ring")
    W("  · right")
    W("    have := Fact.mk hp")
    W(f"    rw [ValGlue.val_mul (a := {c}) (b := X0 M) (by norm_num) hB]")
    W(f"    rcases Nat.lt_or_ge {m} p with hlarge | hsmall")
    W("    · have := val_large p hlarge M hM hB")
    W("      omega")
    conds = " ∨ ".join(f"p = {p}" for p in small)
    W(f"    · have hcase : {conds} ∨ ({' ∧ '.join(f'p ≠ {p}' for p in small)}) := by omega")
    W(f"      rcases hcase with {' | '.join(['rfl']*len(small) + ['hne'])}")
    for p in small:
        vc = vp(c, p)
        W(f"      · have h := val_p{p}{'_even' if even else ''} M hM {'hev ' if even else ''}hB")
        W(f"        have hc : padicValInt {p} ({c} : ℤ) = {vc} := ValGlue.val_eq {vc} {p**vc} {p**(vc+1)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        W(f"        omega")
    W(f"      · exfalso")
    W(f"        interval_cases p <;> first | omega | norm_num at hp")
    W("")

# final theorems
Dstr = "5" + "".join(f" * ((M : ℤ) + {i})" for i in range(2, m+1))
gstr = f"(M : ℤ) ^ {a_} * ((M : ℤ) + 1) ^ {b0}"
tgt = f"(M : ℤ) ^ {a_} * ((M : ℤ) + 1) ^ {b0+2}"
Pstr = lp(Pp, M, '(M:ℤ)'); Qstr = lp(Qp, M, '(M:ℤ)')
contig_hyp = "" if contig_exists else f"\n    (hc : {Dstr} * Apery.S {m} M = {gstr} * (({Pstr}) * Apery.A M + ({Qstr}) * Apery.A (M - 1)))"
for even in (False, True):
    c = c_even if even else c_all
    nm = f"main{m}_even" if even else f"main{m}"
    hev = " (hev : M % 2 = 0)" if even else ""
    W(f"theorem {nm} (M : ℕ) (hM : 1 ≤ M){hev}{contig_hyp} : {tgt} ∣ {c} * Apery.S {m} M := by")
    W(f"  obtain ⟨H, hH⟩ := {'T_dvd_even' if even else 'T_dvd'} M hM{' hev' if even else ''}")
    if contig_exists:
        W(f"  have hc := contig{m} M hM")
    W(f"  have hX : X0 M = ({Pstr}) * Apery.A M + ({Qstr}) * Apery.A (M - 1) := by unfold X0 a0 b0; ring")
    W("  unfold T at hH")
    W("  refine ⟨H, ?_⟩")
    W(f"  have key : ({Dstr}) * ({c} * Apery.S {m} M) = ({Dstr}) * ({tgt} * H) := by")
    W(f"    linear_combination {c} * hc + {gstr} * hH - {gstr} * {c} * hX")
    W("  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM")
    W("  exact mul_left_cancel₀ (by positivity) key")
    W("")
# Bala's form at M = 2n
g2 = math.gcd(c_even, 2**a_); cb = c_even // g2; extra = 2**a_ // g2
W(f"/-- Bala's form: `n^{a_} (2n+1)^{b0+2} ∣ {cb} S_{m}(2n)`. -/")
W(f"theorem bala_m{m} (n : ℕ) (hn : 1 ≤ n){contig_hyp.replace('(M : ℤ)', '(2 * (n : ℤ))').replace('Apery.S ' + str(m) + ' M', 'Apery.S ' + str(m) + ' (2 * n)').replace('Apery.A M', 'Apery.A (2 * n)').replace('Apery.A (M - 1)', 'Apery.A (2 * n - 1)')} :")
W(f"    (n : ℤ) ^ {a_} * (2 * (n : ℤ) + 1) ^ {b0+2} ∣ {cb} * Apery.S {m} (2 * n) := by")
W(f"  have h := main{m}_even (2 * n) (by omega) (by omega){'' if contig_exists else ' (by push_cast at hc ⊢; linear_combination hc)'}")
W("  push_cast at h")
W("  obtain ⟨D, hD⟩ := h")
W(f"  refine ⟨{extra} * D, mul_left_cancel₀ (by norm_num : ({g2} : ℤ) ≠ 0) ?_⟩")
W("  linear_combination hD")
W("")
W(f"end Bala357559Val{m}")
W("")
if contig_exists:
    W(f"#print axioms Bala357559Val{m}.main{m}")
    W(f"#print axioms Bala357559Val{m}.bala_m{m}")
open(OUT, 'w', encoding='utf-8', newline='\n').write("\n".join(out) + "\n")
print(f"wrote {OUT}: {len(out)} lines; classes: {len(cls_names)}, facts: {len(fact_names)}, poly lemmas: {len(poly_names)}, rel lemmas: {len(rel_names)}", file=sys.stderr)
