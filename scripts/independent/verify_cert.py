"""Independent re-verification of a valuation-prover certificate log.
Usage: verify_cert.py LOGFILE m [--even]
Uses cofactors chain_m{m}.json (independently derived), its own Lucas-relation derivation, its own valuation
bookkeeping.  Checks: (a) primes covered, (b) exhaustive class lists, (c) each witness bound proved on the whole
class by finitely many evaluations, (d) the settled inequality for all v >= e."""
import sys, re, json, os
from math import comb
OUT = os.path.join("certificates", "independent")   # run from the repository root
log, m = sys.argv[1], int(sys.argv[2]); EVEN = '--even' in sys.argv
co = {int(j): v for j, v in json.load(open(os.path.join(OUT, f"chain_m{m}.json"))).items()}
txt = open(log).read()
c = int(re.search(r"target: T \| (\d+) B", txt).group(1))
a_ = 3 if m % 2 == 0 else 2; b0 = 1 if m % 2 == 0 else 2
assert re.search(rf"M\^{a_} \(M\+1\)\^{b0+2} \| {c} S_{m}\(M\)", txt)
assert ('[even M only]' in txt) == EVEN

def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
def vp(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
def A(n): return sum((-1)**(n+j)*comb(n, j)*comb(n+j, j)**2 for j in range(n+1))
def ev(cs, x, mod):
    r = 0
    for v in reversed(cs): r = (r*x + v) % mod
    return r
def vanishes(cs, r, e, p, L):
    """p^L | f(M) for all M = r mod p^e (f in Z[M]); f(M) mod p^L depends on M mod p^max(L,e)"""
    if L <= 0: return True
    q = p**e; mod = p**L
    return all(ev(cs, r + q*t, mod) == 0 for t in range(p**max(0, L - e)))

blocks = re.findall(r"== certificate p=(\d+), classes mod \d+\^(\d+)\n((?:  M=.*\n?)*)", txt)
cert = {}
for p, e, body in blocks:
    p, e = int(p), int(e)
    lines = re.findall(r"M=(\d+): j=(\d+), v_p\(X_\d+\)>=(\d+) \[(.*?)\]", body)
    cert[p] = (e, [(int(r), int(j), int(lb), how) for r, j, lb, how in lines])
need = {p for p in range(2, m+1) if isprime(p)} | {5}
assert need <= set(cert), (need, set(cert))
Amod = {p: [A(b) % p for b in range(p)] for p in cert}
vc = {p: vp(c, p) for p in cert}
problems = 0
def bad(*a):
    global problems; problems += 1; print('  PROBLEM', *a)
for p, (e, lst) in sorted(cert.items()):
    q = p**e
    if q <= m: bad(p, 'modulus too small')
    rs = [r for r, *_ in lst]
    expect = [r for r in range(q) if not (EVEN and p == 2 and r % 2)]
    if sorted(rs) != expect or len(set(rs)) != len(rs): bad(p, 'class list not exhaustive', len(rs), len(expect))
    for r, j, lb, how in lst:
        al, be = co[j]
        # ---- (c) bound on v_p(X_j), X_j = al*A_{n+1} + be*A_n, n = M+j-1
        n0 = (r + j - 1) % q
        if how == 'poly':
            ok = vanishes(al, r, e, p, lb) and vanishes(be, r, e, p, lb)
        else:
            # independent derivation of a relation lam*A_n = mu*A_{n+1} (mod p) on the class
            if p == 2: lam, mu = 1, 1                      # all A_n odd
            elif p == 5: lam, mu = 3, 1                    # A_{n+1} = 3 A_n (mod 5)  (Lemma L5)
            else:
                digs = [(n0 // p**i) % p for i in range(e)]
                s = 0
                while s < e and digs[s] == p - 1: s += 1
                if s == e: lam, mu = 0, 0
                else:
                    x = digs[s]                            # n = ...x(p-1)^s, n+1 = ...(x+1)0^s
                    lam, mu = Amod[p][x+1], Amod[p][x]*pow(Amod[p][p-1], s, p) % p
            mt = re.fullmatch(r"lucas A_n=(\d+)A_\(n\+1\)", how)
            if mt:
                cc = int(mt.group(1))
                if lam % p == 0 or (mu * pow(lam, -1, p) - cc) % p: ok = False; print('   relation mismatch', p, r, j, how, lam, mu)
                else:
                    comb_ = [ (x + cc*y) for x, y in zip(al + [0]*(len(be)-len(al)), be + [0]*(len(al)-len(be))) ]
                    ok = vanishes(comb_, r, e, p, lb) and vanishes(be, r, e, p, lb - 1)
            elif how == 'lucas p|A_(n+1)':
                if not (lam % p == 0 and mu % p): ok = False; print('   p|A relation not derivable', p, r, j)
                else: ok = vanishes(al, r, e, p, lb - 1) and vanishes(be, r, e, p, lb)
            else: ok = False; print('   unknown tag', how)
        if not ok: bad(p, r, j, lb, how, 'bound not proved')
        # ---- (d) settled inequality
        known = {}; i0 = None
        for i in range(m+1):
            if (r + i) % q == 0: i0 = i
            else: known[i] = vp((r+i) % q, p)
        def vT(v):
            val = lambda i: v if i == i0 else known[i]
            return (1 if p == 5 else 0) + 2*val(1) + sum(val(i) for i in range(2, m+1))
        def vBlow(v):
            val = lambda i: v if i == i0 else known[i]
            if j == 0: return lb
            if j == 1: return 2*val(1) + lb - 2*val(0)
            return val(j) + lb - 2*val(0) - sum(val(i) for i in range(2, j))
        if i0 is None: okd = vBlow(0) + vc[p] >= vT(0)
        else:   # both sides affine in v; check v = e and slope
            okd = vBlow(e) + vc[p] >= vT(e) and (vBlow(e+1) - vBlow(e)) >= (vT(e+1) - vT(e))
        if not okd: bad(p, r, j, lb, 'settled inequality fails')
    print(f"p={p}: {len(lst)} classes mod {p}^{e} checked")
print(f"{log} m={m} c={c} even={EVEN}: {'ALL OK' if problems == 0 else str(problems)+' PROBLEMS'}")
