# Explore the Whipple orbit of the balanced terminating 4F3 representing A374605:
#   a(n) = C(3n,n) * 4F3(-n,-n,(3n+1)/2,(3n+2)/2 ; 1,1,n+1/2 ; 1)
# Whipple (DLMF 16.4.14): 4F3(-n,a,b,c; d,e,f;1) = (e-a)_n (f-a)_n / ((e)_n (f)_n) * 4F3(-n,a,d-b,d-c; d,a-e-n+1,a-f-n+1;1)  when d+e+f=a+b+c-n+1.
# For each representation we compute the termwise p-adic valuations (prefactor included) for primes p and n in Bala's range.
import sys
from fractions import Fraction as Fr
from math import comb
from itertools import permutations

def poch(x, k):
    r = Fr(1)
    for i in range(k): r *= (x + i)
    return r

def vp(x, p):
    if x == 0: return 99
    x = Fr(x); v = 0
    num, den = x.numerator, x.denominator
    while num % p == 0: num //= p; v += 1
    while den % p == 0: den //= p; v -= 1
    return v

def terms(n, top, bot, pref):
    # top = [a,b,c] (besides -n), bot=[d,e,f]; returns list of pref * t_k
    out = []
    for k in range(n+1):
        t = poch(Fr(-n), k)
        for x in top: t *= poch(x, k)
        for y in bot: t /= poch(y, k)
        t /= poch(Fr(1), k)
        out.append(pref * t)
    return out

def whipple(n, top, bot, pref, ia, idd):
    a = top[ia]; b, c = [top[i] for i in range(3) if i != ia]
    d = bot[idd]; e, f = [bot[i] for i in range(3) if i != idd]
    assert d + e + f == a + b + c - n + 1
    # poles: need (e)_n (f)_n nonzero and new bottom params not hitting zero within k<=n
    den = poch(e, n) * poch(f, n)
    if den == 0: return None
    newpref = pref * poch(e - a, n) * poch(f - a, n) / den
    newtop = [a, d - b, d - c]
    newbot = [d, a - e - n + 1, a - f - n + 1]
    for y in newbot:
        for k in range(n):
            if y + k == 0: return None
    return (newtop, newbot, newpref)

def canon(top, bot):
    return (tuple(sorted(top)), tuple(sorted(bot)))

def a_direct(n): return sum(comb(n,k)**2*comb(n+k,k)*comb(3*n+2*k,n) for k in range(n+1))

def explore(n, p, depth=4, show_all=False):
    top0 = [Fr(-n), Fr(3*n+1, 2), Fr(3*n+2, 2)]
    bot0 = [Fr(1), Fr(1), Fr(n, 1) + Fr(1, 2)]
    pref0 = Fr(comb(3*n, n))
    assert sum(terms(n, top0, bot0, pref0)) == a_direct(n)
    seen = {canon(top0, bot0): (top0, bot0, pref0)}
    frontier = [(top0, bot0, pref0)]
    for _ in range(depth):
        new = []
        for (top, bot, pref) in frontier:
            for ia in range(3):
                for idd in range(3):
                    r = whipple(n, top, bot, pref, ia, idd)
                    if r is None: continue
                    key = canon(r[0], r[1])
                    if key in seen: continue
                    seen[key] = r
                    new.append(r)
        frontier = new
    results = []
    for key, (top, bot, pref) in seen.items():
        ts = terms(n, top, bot, pref)
        assert sum(ts) == a_direct(n), (top, bot)
        vals = [vp(t, p) for t in ts]
        results.append((min(vals), top, bot, pref, vals))
    results.sort(key=lambda r: -r[0])
    print(f"n={n} p={p}: {len(seen)} representations; best min termwise v_p = {results[0][0]}")
    for r in results[:6] if not show_all else results:
        print("  minv=%d top=%s bot=%s pref=%s vals=%s" % (r[0], [str(x) for x in r[1]], [str(x) for x in r[2]], r[3], r[4]))
    return results

if __name__ == "__main__":
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    for n in range(-(-(2*p+1)//3), p):
        explore(n, p)
