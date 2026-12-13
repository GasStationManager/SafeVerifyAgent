# Test the Lean's per-character inequalities against known spectral points:
# the quantum functionals F^theta (= support functionals on the free/tight tensors used here).
# Author: auditor's own computation. Pure numpy, no data from the audited tree.
import numpy as np, itertools, math, sys

def support_C(a, b):
    """support of polynomialTensor a b: (i,j,i+j), legs X=Fin a, Y=Fin b, Z=Fin(a+b-1)"""
    return [(i, j, i + j) for i in range(a) for j in range(b)], (a, b, a + b - 1)

def log_support_functional(supp, dims, th, iters=4000):
    """max over probability P on supp of sum_k th_k H(P_k) (nats), by exponentiated gradient.
    Returns (value, certified upper bound) using the Frank-Wolfe duality gap."""
    S = np.array(supp)
    n = len(S)
    P = np.full(n, 1.0 / n)
    def marg(P):
        return [np.bincount(S[:, k], weights=P, minlength=dims[k]) for k in range(3)]
    def val_grad(P):
        ms = marg(P)
        v = 0.0
        g = np.zeros(n)
        for k in range(3):
            m = ms[k]
            nz = m > 0
            v += th[k] * -(m[nz] * np.log(m[nz])).sum()
            lm = np.where(m > 0, np.log(np.where(m > 0, m, 1)), -50.0)
            g += th[k] * (-lm[S[:, k]] - 1.0)
        return v, g
    eta = 1.0
    for _ in range(iters):
        v, g = val_grad(P)
        P = P * np.exp(eta * (g - g.max()))
        P /= P.sum()
    v, g = val_grad(P)
    gap = g.max() - (P * g).sum()   # concavity: OPT <= v + gap
    return v, v + gap

def F(a, b, th):
    supp, dims = support_C(a, b)
    lo, hi = log_support_functional(supp, dims, th)
    return math.exp(lo), math.exp(hi)

def perm(th, which):
    # which: 'id' or 'yz' (swap Y and Z legs of the tensor <-> swap theta_2, theta_3)
    return th if which == 'id' else (th[0], th[2], th[1])

def run(thetas, amax=5, nmax=14):
    worst = {'concave': 1e9, 'trip': 1e9, 'logbound': 1e9, 'quad': 1e9}
    for th in thetas:
        pX = th[1] + th[2]           # F^th(dotX n) = n^(th2+th3)
        if pX <= 1e-9:
            continue
        r = 1.0 / pX
        thyz = perm(th, 'yz')
        for a in range(1, amax + 1):
            vals = [None] + [F(a, n, th) for n in range(1, nmax + 3)]
            # R3: F(C(a,n)) <= a+n-1
            for n in range(1, nmax + 3):
                worst['logbound'] = min(worst['logbound'], (a + n - 1) - vals[n][0])
            # R1: concavity of n -> F(C(a,n))^(1/pX); use certified hi/lo to be conservative
            for n in range(1, nmax + 1):
                lhs = vals[n][1] ** r + vals[n + 2][1] ** r      # upper ends
                rhs = 2 * vals[n + 1][0] ** r                    # lower end
                worst['concave'] = min(worst['concave'], (rhs - lhs) / rhs)
            # R2: 2 F(C(a,h))^r + F_yz(C(a,h))^r <= F(C(a,3h+a-1))^r
            for h in range(1, 5):
                big = F(a, 3 * h + a - 1, th)
                lhs = 2 * F(a, h, th)[1] ** r + F(a, h, thyz)[1] ** r
                rhs = big[0] ** r
                worst['trip'] = min(worst['trip'], (rhs - lhs) / rhs)
        # quadratic form at integer A,B,C (character_bound), pY = th0+th2, pZ = th0+th1
        pY, pZ = th[0] + th[2], th[0] + th[1]
        for A, B, C in itertools.product(range(1, 7), repeat=3):
            q = (A + B + C) ** 2 - 4 * (pX * B * C + pY * A * C + pZ * A * B)
            worst['quad'] = min(worst['quad'], q)
    return worst

if __name__ == '__main__':
    rng = np.random.default_rng(1)
    thetas = [(1/3, 1/3, 1/3), (0, 1/2, 1/2), (0, 1, 0), (0, 0, 1), (1/2, 1/2, 0), (1/2, 0, 1/2),
              (0.2, 0.3, 0.5), (0.6, 0.2, 0.2), (0.1, 0.8, 0.1), (0.05, 0.05, 0.9)]
    thetas += [tuple(x) for x in rng.dirichlet([1, 1, 1], size=10)]
    w = run(thetas)
    print("theta count:", len(thetas))
    print("min relative slack, concavity  R1 (>= -1e-6 means OK):", w['concave'])
    print("min relative slack, tripling   R2 (>= -1e-6 means OK):", w['trip'])
    print("min slack, rank bound          R3 (>= 0 OK):", w['logbound'])
    print("min slack, character_bound quadratic over A,B,C<=6 (>=0 OK):", w['quad'])
    # sample values for the record
    for th in [(1/3, 1/3, 1/3), (0.2, 0.3, 0.5)]:
        print("theta", th, "F(C(3,n)) n=1..6:", [round(F(3, n, th)[0], 4) for n in range(1, 7)])
