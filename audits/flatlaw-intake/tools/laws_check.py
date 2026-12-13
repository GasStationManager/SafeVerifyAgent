"""Consistency check for question (c): does the CONCLUSION of the flat law (delta = mean width)
itself satisfy the laws the Lean takes for delta (DiagonalPriceLawsOn, EuclideanPrice.lean:24-30)?
If mean width violated one of them, no spectral price with a nontrivial chart could exist and the
headline would be vacuous. Laws: monotone, intersecting submodular, jointly convex, pair = distance,
triangle <= half perimeter.  Mean width in R^2 computed exactly (half perimeter of the convex hull);
in R^3 by Monte Carlo with common random numbers (same Gaussian sample for every set).
Negative control: a set function known to violate submodularity (diameter squared) must be caught."""
import math, random, itertools
random.seed(7)
def hull(P):
    P = sorted(set(P))
    if len(P) <= 1: return P
    def cr(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lo, up = [], []
    for p in P:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]
def W2(S):
    H = hull(S)
    if len(H) == 1: return 0.0
    return sum(math.dist(H[i], H[(i+1) % len(H)]) for i in range(len(H))) / 2
G3 = [[random.gauss(0, 1) for _ in range(3)] for _ in range(60000)]
def W3(S, se=False):
    v = [max(sum(a*b for a, b in zip(g, s)) for s in S) for g in G3]
    m = sum(v)/len(v); c = math.sqrt(2*math.pi)
    if not se: return c*m
    return c*m, c*math.sqrt(max(sum(x*x for x in v)/len(v) - m*m, 0)/len(v))
def tol_exact(W, S, tol):
    # comparison of a Monte Carlo value with an exact one: four standard errors
    return 4*W(S, se=True)[1] if W is W3 else tol
def rnd(d, k): return [tuple(round(random.uniform(-1, 1), 6) for _ in range(d)) for _ in range(k)]
def check(W, d, trials, tol, name):
    bad = {'monotone': 0, 'submod': 0, 'jointconvex': 0, 'pair': 0, 'triangle': 0}
    for _ in range(trials):
        pts = rnd(d, 7)
        A = set(random.sample(pts, 4)); B = set(random.sample(pts, 4))
        if not (A & B): continue
        if W(list(A | B)) + W(list(A & B)) > W(list(A)) + W(list(B)) + tol: bad['submod'] += 1
        if W(list(A)) > W(list(A | B)) + tol: bad['monotone'] += 1
        a, b = rnd(d, 4), rnd(d, 4); t = random.random()
        m = [tuple((1-t)*x + t*y for x, y in zip(p, q)) for p, q in zip(a, b)]
        if W(m) > (1-t)*W(a) + t*W(b) + tol: bad['jointconvex'] += 1
        p, q = rnd(d, 2)
        if abs(W([p, q]) - math.dist(p, q)) > tol_exact(W, [p, q], tol): bad['pair'] += 1
        x, y, z = rnd(d, 3)
        if W([x, y, z]) > (math.dist(x, y) + math.dist(y, z) + math.dist(z, x))/2 + tol_exact(W, [x, y, z], tol): bad['triangle'] += 1
    print(f"{name}: violations over {trials} trials: {bad}")
    return sum(bad.values())
v = check(W2, 2, 3000, 1e-9, "mean width, R^2, exact")
v += check(W3, 3, 60, 0.02, "mean width, R^3, Monte Carlo (tol 0.02 between MC values on common samples; 4 s.e. against exact values)")
def diam2(S): return max((math.dist(p, q)**2 for p in S for q in S), default=0.0)
neg = 0
for _ in range(500):
    pts = rnd(2, 7); A = set(random.sample(pts, 4)); B = set(random.sample(pts, 4))
    if A & B and diam2(list(A | B)) + diam2(list(A & B)) > diam2(list(A)) + diam2(list(B)) + 1e-9: neg += 1
print(f"negative control (diameter^2 is not submodular): {neg} violations -> {'fires' if neg else 'DID NOT FIRE'}")
print("CONSISTENT: mean width satisfies every law taken for delta" if v == 0 else "INCONSISTENCY FOUND")
