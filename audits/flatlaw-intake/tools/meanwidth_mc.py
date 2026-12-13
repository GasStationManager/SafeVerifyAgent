"""Monte Carlo check of the Lean definition
   meanWidth S = sqrt(2*pi) * E[ max_{s in S} <G, s> ],  G ~ N(0, I_D)
(OAI/LinearAlgebra/SpectralBooks/Width.lean:71-72) against the textbook values:
segment -> length, triangle -> half perimeter, also when embedded in higher dimension.
Negative control: the same estimator WITHOUT the sqrt(2*pi) factor must fail."""
import math, random
random.seed(1)
def mw(S, n=400000, norm=True):
    D = len(S[0]); acc = 0.0; acc2 = 0.0
    for _ in range(n):
        g = [random.gauss(0, 1) for _ in range(D)]
        v = max(sum(a*b for a, b in zip(g, s)) for s in S)
        acc += v; acc2 += v*v
    m = acc / n; se = math.sqrt(max(acc2/n - m*m, 0) / n)
    c = math.sqrt(2*math.pi) if norm else 1.0
    return c*m, c*se
def d(a, b): return math.dist(a, b)
cases = {
 'segment len 3 in R^1': ([(0.,), (3.,)], 3.0),
 'segment len 5 in R^3': ([(0.,0.,0.), (3.,4.,0.)], 5.0),
 'triangle 3-4-5 in R^2': ([(0.,0.), (3.,0.), (0.,4.)], 6.0),
 'triangle 3-4-5 in R^3, translated': ([(1.,1.,1.), (4.,1.,1.), (1.,5.,1.)], 6.0),
 'singleton': ([(2.,7.)], 0.0),
 'square side 1 (expect half perimeter 2)': ([(0.,0.),(1.,0.),(0.,1.),(1.,1.)], 2.0),
}
ok = True
for k, (S, want) in cases.items():
    got, se = mw(S)
    good = abs(got-want) < 4*se + 1e-9   # four standard errors
    ok &= good
    print(f"{k:45s} lean-def={got:.4f} textbook={want:.4f} se={se:.4f} {'OK' if good else 'MISMATCH'}")
neg, _ = mw([(0.,), (3.,)], norm=False)
print(f"negative control (no sqrt(2pi)) segment len 3: {neg:.4f} -> {'fires' if abs(neg-3)>0.5 else 'DID NOT FIRE'}")
print('ALL OK' if ok else 'FAILURES')
