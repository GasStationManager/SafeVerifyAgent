import sys, math, numpy as np
sys.path.insert(0, '.')
from spectral_test import log_support_functional, support_C
rng = np.random.default_rng(1)
thetas = [(1/3, 1/3, 1/3), (0, 1/2, 1/2), (0, 1, 0), (0, 0, 1), (1/2, 1/2, 0), (1/2, 0, 1/2),
          (0.2, 0.3, 0.5), (0.6, 0.2, 0.2), (0.1, 0.8, 0.1), (0.05, 0.05, 0.9)]
thetas += [tuple(x) for x in rng.dirichlet([1, 1, 1], size=10)]
def F(a,b,th,it=1500):
    s,d=support_C(a,b); lo,hi=log_support_functional(s,d,th,iters=it); return math.exp(lo),math.exp(hi)
bad=[]
for th in thetas:
    pX=th[1]+th[2]
    if pX<=1e-9: continue
    r=1/pX
    for a in range(1,6):
        v=[None]+[F(a,n,th) for n in range(1,17)]
        for n in range(1,15):
            s=(2*v[n+1][0]**r-(v[n][0]**r+v[n+2][0]**r))/(2*v[n+1][0]**r)
            if s< 1e-6: bad.append((s,th,a,n,[(v[k][0],v[k][1]-v[k][0]) for k in (n,n+1,n+2)]))
bad.sort(key=lambda x:x[0])
for b in bad[:12]: print(b)
print(len(bad))
