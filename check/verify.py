# Exact checks for the paper, independent of the Lean files. Python standard library only.
# usage: python check/verify.py [law|altered|values|range|tail|theorem3|lemma6|prop4]   (all parts by default)
import sys, random, math
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, factorial

def subsets(n): return range(1 << n)
def bits(S): return bin(S).count('1')
def prod(it):
    r = F(1)
    for a in it: r *= a
    return r
def e_trunc(xs, m):
    """sum_{j<=m} (-1)^j e_j(xs)"""
    if m < 0: return F(0)
    e = [F(1)] + [F(0)] * m
    for a in xs:
        for j in range(m, 0, -1): e[j] += a * e[j - 1]
    return sum((-1) ** j * e[j] for j in range(m + 1))
def truncated(x, t, alter=None):
    n = len(x); Q = {}
    for S in subsets(n):
        k = bits(S)
        if k > t: Q[S] = F(0); continue
        ins = [x[i] for i in range(n) if S >> i & 1]; out = [x[i] for i in range(n) if not S >> i & 1]
        Q[S] = prod(ins) * e_trunc(out, t - k)
    if alter: alter(Q)
    return Q
def law_ok(Q, x, t):
    n = len(x)
    if any(q < 0 for q in Q.values()) or sum(Q.values()) != 1: return False
    for k in range(1, t + 1):
        for V in combinations(range(n), k):
            m = sum(1 << i for i in V)
            if sum(q for S, q in Q.items() if S & m == m) != prod(x[i] for i in V): return False
    return True
def b(t, n): return sum(F((-1) ** j * comb(n, j), n ** j) for j in range(t + 1))
def star(t, n): return b(t, n) >= F(n - 2, n - 1) ** (n - 1)

def simplex_point(rng, n, full):
    w = [rng.randint(0, 9) for _ in range(n)]
    if sum(w) == 0: w[0] = 1
    d = sum(w) + (0 if full else rng.randint(1, 9))
    return [F(a, d) for a in w]

def law():
    rng = random.Random(1); c = 0
    for n in range(2, 8):
        for t in range(1, n + 1):
            for r in range(3):
                x = simplex_point(rng, n, r == 0); Q = truncated(x, t)
                assert law_ok(Q, x, t)
                for W in subsets(n):
                    miss = sum(q for S, q in Q.items() if S & W == 0)
                    ws = [x[i] for i in range(n) if W >> i & 1]
                    assert miss == e_trunc(ws, t)
                    if t % 2: assert miss <= prod(1 - a for a in ws)
                assert e_trunc(x, t) <= b(t, n) or not (r == 0 and t >= 1)
                c += 1
    print('truncated law: %d cases with n <= 7; independence, masses and Bonferroni inequalities, exact' % c)

def altered():
    x = [F(1, 5)] * 5
    def a1(Q): Q[0] += F(1, 1000); Q[1] -= F(1, 1000)
    def a2(Q): Q[3] += F(1, 1000); Q[5] -= F(1, 1000)
    def a3(Q):  # moves mass, keeping the marginals but not the pairs
        d = F(1, 1000); Q[0] += d; Q[3] += d; Q[1] -= d; Q[2] -= d
    for k, a in enumerate((a1, a2, a3)):
        assert not law_ok(truncated(x, 3, a), x, 3); print('altered law', k + 1, 'rejected')
    y = [F(1, 2)] * 5   # sum above one: the formula is no longer a law
    assert not law_ok(truncated(y, 3), y, 3); print('sum of marginals above one: rejected')
    x = [F(1, 5)] * 5
    assert not law_ok(truncated(x, 3), x, 4); print('degree 4 with the law of degree 3: rejected')

def values():
    want = {(3,4):F(16,11),(3,5):F(25,17),(5,6):F(648,431),(5,7):F(2401,1585),(5,8):F(4096,2689),
            (7,8):F(262144,172069),(7,9):F(531441,347329)}
    for (t, n), v in want.items():
        assert 1 / (1 - b(t, n)) == v and star(t, n); print('G_%d(%d) = %s = %.6f' % (t, n, v, v))
    for n in range(4, 60): assert 1 / (1 - b(3, n)) == F(3 * n * n, 2 * n * n + 1)

def ranges():
    # integers: b(t,n) n^t vs (n-2)^(n-1) n^t/(n-1)^(n-1)
    for t, lo, hi, top in ((3, 4, 5, 60), (5, 6, 19, 120), (7, 8, 104, 260), (9, 10, 876, 1100)):
        good = [n for n in range(t + 1, top) if star(t, n)]
        assert good == list(range(lo, hi + 1)); print('t=%d: condition (2) holds exactly for %d..%d (among t < n < %d)' % (t, lo, hi, top))
    c = 0
    for t in range(3, 16, 2):
        n = t + 1
        while 8 * n * n <= factorial(t + 1) and n < 260: assert star(t, n); n += 1; c += 1
    print('8n^2 <= (t+1)! is enough in the %d cases tried' % c)

def tail():
    """condition (2) fails for all n >= N: a_{n-1} >= (1/e)(1 - 1/(2m) - 1/(3m(m-1))), m = n-1, and a polynomial in k = n-N
    with all coefficients positive"""
    def mul(p, q):
        r = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, c in enumerate(q): r[i + j] += a * c
        return r
    def add(p, q, c=1):
        r = [F(0)] * max(len(p), len(q))
        for i, a in enumerate(p): r[i] += a
        for i, a in enumerate(q): r[i] += c * a
        return r
    for t, N in ((3, 60), (5, 120), (7, 260), (9, 1100)):
        e = sum(F((-1) ** j, factorial(j)) for j in range(t + 7))       # odd last index: smaller than 1/e
        assert (t + 6) % 2
        n = [F(N), F(1)]; n1 = [F(N - 1), F(1)]; n2 = [F(N - 2), F(1)]   # n, n-1, n-2 as polynomials in k
        # n^t * n1 * n2 * [ e(1 - 1/(2 n1) - 1/(3 n1 n2)) - b ]
        br = add(add(mul(n1, n2), n2, F(-1, 2)), [F(1)], F(-1, 3)); left = [e * a for a in br]
        for _ in range(t): left = mul(left, n)
        B = [F(0)]
        for j in range(t + 1):
            p = [F((-1) ** j, factorial(j))]
            for i in range(j): p = mul(p, [F(N - i), F(1)])
            for _ in range(t - j): p = mul(p, n)
            B = add(B, p)
        d = add(left, mul(B, mul(n1, n2)), -1)
        assert all(a > 0 for a in d) and len(d) == t + 3
        print('t=%d: condition (2) fails for all n >= %d (polynomial with %d positive coefficients)' % (t, N, len(d)))

def minempty(p):
    """least Q(empty) over (n-1)-wise independent laws, exact"""
    n = len(p)
    def m(S): return prod(p[i] if S >> i & 1 else 1 - p[i] for i in range(n))
    ev = min(m(S) for S in subsets(n) if bits(S) % 2 == 0)
    return m(0) - ev

def theorem3():
    rng = random.Random(2)
    for n in (3, 4, 5, 6, 7, 8):
        if n % 2 == 0:
            best = F((n - 1) ** n - 1, n ** n); assert minempty([F(1, n)] * n) == best
        else:
            h = lambda a: (n - 1) * a * ((1 - a) ** (n - 1) - a ** (n - 1))
            lo, hi = F(0), F(1, n)
            g = lambda a: (1 - a) ** (n - 2) * (1 - n * a) - n * a ** (n - 1)
            for _ in range(60):
                mid = (lo + hi) / 2
                if g(mid) > 0: lo = mid
                else: hi = mid
                lo = F(math.floor(lo * 2 ** 70), 2 ** 70); hi = F(math.ceil(hi * 2 ** 70), 2 ** 70)
            best = h(lo); a = lo
            assert minempty([1 - (n - 1) * a] + [a] * (n - 1)) == best
            print('n=%d a=%.12f' % (n, a))
        worst = F(0)
        for r in range(400 if n < 7 else 120):
            if r % 2: p = simplex_point(rng, n, True)
            else:
                w = [100 + rng.randint(-6, 6) for _ in range(n)]; p = [F(v, sum(w)) for v in w]
            v = minempty(p); worst = max(worst, v); assert v <= best + F(1, 2 ** 50)
        print('n=%d G_%d(%d)=%.10f  best random point %.6f <= %.6f' % (n, n - 1, n, 1 / (1 - best), worst, best))

def lemma6():
    """Lemma 6: random antichains and random weighted coverage functions, in fractions"""
    rng = random.Random(3); least = {}; c = 0
    for _ in range(3000):
        n = rng.choice((3, 4, 5)); full = 1 << n; fam = []
        for _ in range(rng.randint(1, 6)):
            S = rng.randrange(1, full)
            if all((S & R) != S and (S & R) != R for R in fam): fam.append(S)
        if max(map(bits, fam)) < 2: continue
        w = [rng.randint(1, 9) for _ in fam]; P = {S: F(a, sum(w)) for S, a in zip(fam, w)}
        x = [sum(q for S, q in P.items() if S >> i & 1) for i in range(n)]
        cov = [(rng.randrange(1, full), rng.randint(1, 5)) for _ in range(rng.randint(1, 4))]
        if rng.random() < .3: cov = [(full - 1, 1)]
        ep = sum(a * sum(q for S, q in P.items() if S & U) for U, a in cov)
        ex = sum(a * (1 - prod(1 - x[i] for i in range(n) if U >> i & 1)) for U, a in cov)
        cm = 1 - F(n - 2, n - 1) ** (n - 1)
        assert ex >= cm * ep; c += 1
        if ep: least[n] = min(least.get(n, F(9)), ex / ep / cm)
    print('Lemma 6: %d cases; least ratio to the bound: %s' % (c, {k: round(float(v), 4) for k, v in sorted(least.items())}))

def prop4():
    """Proposition 4: H >= f for m1 <= 6 single elements and m2 <= 4 pairs, and the three values of E H"""
    def e(z, k): return sum(prod(F(a) for a in c) for c in combinations(z, k))
    def H(C1, C2, C3, e1, e2, e3, se1, se2, c2e1, sw):
        return (C1 - F(7, 8) * C2 + F(5, 8) * C3 + F(1, 2) * e1 - F(1, 4) * e2 + F(1, 8) * e3
                - F(15, 32) * se1 + F(3, 16) * se2 + F(5, 16) * c2e1 + F(1, 16) * sw)
    c = 0
    for s in range(7):
        for z in combinations_with_replacement(range(3), 4):
            e1, e2, e3, w = e(z, 1), e(z, 2), e(z, 3), z.count(2)
            f = 1 if s else 1 - prod(1 - F(a, 2) for a in z)
            assert H(s, comb(s, 2), comb(s, 3), e1, e2, e3, s * e1, s * e2, comb(s, 2) * e1, s * w) >= f; c += s > 0
    for m1, m2, a, q, want in ((4, 4, F(3, 28), F(1, 7), F(43904, 29353)), (5, 4, F(1, 10), F(1, 8), F(2560, 1707)),
                               (6, 4, F(1, 12), F(1, 8), F(13824, 9199))):
        assert m1 * a + m2 * q == 1
        S = [comb(m1, i) * a ** i for i in range(4)]; E = [comb(m2, i) * (2 * q) ** i for i in range(4)]
        v = 1 / H(S[1], S[2], S[3], E[1], E[2], E[3], S[1] * E[1], S[1] * E[2], S[2] * E[1], S[1] * m2 * q * q)
        n = m1 + 2 * m2; assert v == want and v > F(3 * n * n, 2 * n * n + 1); print('G_3(%d) >= %s = %.5f > %.5f' % (n, v, v, F(3 * n * n, 2 * n * n + 1)))
    assert F(13824, 9199) > F(3, 2); print('H >= f in the %d cases with s >= 1, and for s = 0' % c)

T = dict(law=law, altered=altered, values=values, range=ranges, tail=tail, theorem3=theorem3, lemma6=lemma6, prop4=prop4)
for k in sys.argv[1:] or T: T[k]()
print('all checks passed')
