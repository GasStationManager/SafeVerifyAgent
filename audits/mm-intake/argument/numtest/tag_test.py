# Shared-tag inequality and the determinant chain on quantum/support functionals (auditor's own check).
# shared(C(a+1,b+3), C(a+1,b+1)) is tight (offsets per branch), so the support functional is the
# max over distributions on its support.
import math, numpy as np, sys
sys.path.insert(0, '.')
from spectral_test import log_support_functional, support_C

def shared_support(a1, b3, b1):
    s = []
    for i in range(a1):
        for j in range(b3): s.append((i, j, i + j))
        for j in range(b1): s.append((i, b3 + j, a1 + b3 - 1 + i + j))
    return s, (a1, b3 + b1, (a1 + b3 - 1) + (a1 + b1 - 1))

def val(supp, dims, th, it=2500):
    return math.exp(log_support_functional(supp, dims, th, iters=it)[0])

rng = np.random.default_rng(7)
thetas = [(1/3,1/3,1/3),(0.2,0.3,0.5),(0.6,0.2,0.2),(0,0.5,0.5)] + [tuple(x) for x in rng.dirichlet([1,1,1], size=4)]
worst_tag, worst_det = 1e9, 1e9
for th in thetas:
    p = th[1] + th[2]
    for a in range(0, 4):
        for b in range(0, 4):
            sh = val(*shared_support(a + 1, b + 3, b + 1), th)
            c3 = val(*support_C(a + 1, b + 3), th); c1 = val(*support_C(a + 1, b + 1), th)
            c2 = val(*support_C(a + 1, b + 2), th)
            tag = (c3 ** (1 / p) + c1 ** (1 / p)) ** p
            r_=(sh - tag) / sh
            if r_ < -1e-9:
                sh2 = val(*shared_support(a + 1, b + 3, b + 1), th, it=30000); c3b = val(*support_C(a + 1, b + 3), th, it=30000); c1b = val(*support_C(a + 1, b + 1), th, it=30000)
                r_ = (sh2 - (c3b ** (1 / p) + c1b ** (1 / p)) ** p) / sh2
                print('  recheck', th, a, b, 'slack at 2500 it', (sh - tag) / sh, 'at 30000 it', r_)
            worst_tag = min(worst_tag, r_)
            worst_det = min(worst_det, (2 ** p * c2 - sh) / sh)
print("min rel slack  F(shared) - (F(C3)^(1/p)+F(C1)^(1/p))^p :", worst_tag)
print("min rel slack  2^p F(C(a+1,b+2)) - F(shared)            :", worst_det)
# irreversibility barrier for polynomial multiplication C(a,a): R~ = 2a-1, Q~ = a  =>  2 i = 2 log(2a-1)/log a
for a in [2, 4, 16, 64, 256, 300, 1024, 10**6]:
    print("a=%d  2*log(2a-1)/log a = %.4f" % (a, 2 * math.log(2 * a - 1) / math.log(a)))
a = 2
while 2 * math.log(2 * a - 1) / math.log(a) > 2.25: a += 1
print("smallest a with barrier <= 9/4:", a)
