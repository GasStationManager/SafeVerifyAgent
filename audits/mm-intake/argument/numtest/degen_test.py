# Brute-force re-check of the three explicit degenerations used on the route to character_bound.
# Auditor's own re-implementation from the definitions read in the Lean source (not executed from it).
import numpy as np, itertools, random

def restrict(Am, Bm, Cm, T, p=None):
    # T'(x',y',z') = sum A[x',x] B[y',y] C[z',z] T[x,y,z]
    m = (lambda X: X % p) if p else (lambda X: X)
    R = m(np.einsum('ax,xyz->ayz', Am, T))
    R = m(np.einsum('by,ayz->abz', Bm, R))
    R = m(np.einsum('cz,abz->abc', Cm, R))
    return R

# ---------- 1. charged separation (Upper/Separation.lean) over F_p ----------
def prim_root(L, p):
    for z in range(2, p):
        if pow(z, L, p) == 1 and all(pow(z, L // q, p) != 1 for q in range(2, L + 1) if L % q == 0 and all(q % r for r in range(2, q))):
            return z
    raise ValueError

def separation_check(M, p, dX=2, dY=2, dZ=2, seed=0):
    rnd = random.Random(seed)
    A = [np.array([[[rnd.randrange(p) for _ in range(dZ)] for _ in range(dY)] for _ in range(dX)], dtype=np.int64) for _ in range(M)]
    N = 5 * M
    L = N if N % p else N - 1          # Fourier.lean: 5M, or 5M-1 if 5M = 0 in the field
    assert L % p and 3 * M <= L <= 5 * M
    zeta = prim_root(L, p); Linv = pow(L, p - 2, p)
    w = [Linv if r < L else 0 for r in range(N)]
    # source: direct sum of N copies of shared A. index: X=(r,x), Y=(r,h,y), Z=(r,h,z)
    SX, SY, SZ = N * dX, N * M * dY, N * M * dZ
    S = np.zeros((SX, SY, SZ), dtype=np.int64)
    for r in range(N):
        for h in range(M):
            for x, y, z in itertools.product(range(dX), range(dY), range(dZ)):
                S[r * dX + x, (r * M + h) * dY + y, (r * M + h) * dZ + z] = A[h][x, y, z]
    # target index: X=(g,x), Y=(h,y,u), Z=(h,z,v)
    TX, TY, TZ = M * dX, M * dY * M, M * dZ * M
    zp = lambda e: pow(zeta, e % L, p)
    ok = True
    for t in [1, 2, 3, p - 1]:
        tp = lambda e: pow(t, e % (p - 1), p)
        Am = np.zeros((TX, SX), dtype=np.int64); Bm = np.zeros((TY, SY), dtype=np.int64); Cm = np.zeros((TZ, SZ), dtype=np.int64)
        for g, x in itertools.product(range(M), range(dX)):
            for r in range(N):
                Am[g * dX + x, r * dX + x] = tp(g * g) * zp(r * 2 * g) % p
        for h, y, u in itertools.product(range(M), range(dY), range(M)):
            for r in range(N):
                Bm[(h * dY + y) * M + u, (r * M + h) * dY + y] = tp(h * u - h * h) * zp(r * (u - h)) % p
        for h, z, v in itertools.product(range(M), range(dZ), range(M)):
            for r in range(N):
                Cm[(h * dZ + z) * M + v, (r * M + h) * dZ + z] = tp(-h * v) * w[r] * zp(r * (-v - h)) % p
        R = restrict(Am, Bm, Cm, S, p)
        # expected: separationPolynomial evaluated at t
        E = np.zeros_like(R); E0 = np.zeros_like(R)
        for g, h, u, v in itertools.product(range(M), repeat=4):
            if u - v + 2 * (g - h) == 0:
                for x, y, z in itertools.product(range(dX), range(dY), range(dZ)):
                    E[g * dX + x, (h * dY + y) * M + u, (h * dZ + z) * M + v] = tp((g - h) ** 2) * A[h][x, y, z] % p
                    if g == h:
                        E0[g * dX + x, (h * dY + y) * M + u, (h * dZ + z) * M + v] = A[h][x, y, z]
        ok &= np.array_equal(R, E)
    # constant coefficient must be  (+)_h A_h (x) dotX(M)
    D = np.zeros_like(E0)
    for h in range(M):
        for x, y, z, u in itertools.product(range(dX), range(dY), range(dZ), range(M)):
            D[h * dX + x, (h * dY + y) * M + u, (h * dZ + z) * M + u] = A[h][x, y, z]
    ok &= np.array_equal(E0, D)
    return ok, L

# ---------- 2. determinant filtration (Upper/PolynomialFiltration.lean) over Z ----------
def poly(a, b):
    T = np.zeros((a, b, a + b - 1), dtype=np.int64)
    for i in range(a):
        for j in range(b):
            T[i, j, i + j] = 1
    return T

def determinant_check(a, b):
    # doubled: X=Fin(a+1), Y=inl Fin(b+2) | inr Fin(b+2), Z=inl Fin(a+b+2) | inr Fin(a+b+2)
    Y0, Z0 = b + 2, a + b + 2
    D = np.zeros((a + 1, 2 * Y0, 2 * Z0), dtype=np.int64)
    for i in range(a + 1):
        for j in range(Y0):
            D[i, j, i + j] = 1; D[i, Y0 + j, Z0 + i + j] = 1
    # new Y: inl Fin(b+3) | inr Fin(b+1);  new Z: inl Fin(a+b+3) | inr Fin(a+b+1)
    nY, nZ = (b + 3) + (b + 1), (a + b + 3) + (a + b + 1)
    Bm = np.zeros((nY, 2 * Y0), dtype=np.int64)
    for j in range(b + 3):
        Bm[j, j if j < b + 2 else Y0 + b + 1] = 1
    for j in range(b + 1):
        Bm[b + 3 + j, Y0 + j] += 1; Bm[b + 3 + j, j + 1] -= 1
    Cm = np.zeros((nZ, 2 * Z0), dtype=np.int64)
    for k in range(a + b + 3):
        for j in range(Z0):
            if j == k: Cm[k, j] = 1
            if j + 1 == k: Cm[k, Z0 + j] = 1
    for k in range(a + b + 1):
        Cm[a + b + 3 + k, Z0 + k] = 1
    R = restrict(np.eye(a + 1, dtype=np.int64), Bm, Cm, D)
    # weights: Y inl 0, inr -1 ; Z inl 0, inr +1 ; X 0
    wY = [0] * (b + 3) + [-1] * (b + 1); wZ = [0] * (a + b + 3) + [1] * (a + b + 1)
    ok = True; G = np.zeros_like(R)
    for i, y, z in zip(*np.nonzero(R)):
        wt = wY[y] + wZ[z]
        ok &= wt >= 0
        if wt == 0: G[i, y, z] = R[i, y, z]
    # graded = shared( C(a+1,b+3), C(a+1,b+1) )
    E = np.zeros_like(R)
    E[:, :b + 3, :a + b + 3] = poly(a + 1, b + 3); E[:, b + 3:, a + b + 3:] = poly(a + 1, b + 1)
    return ok and np.array_equal(G, E)

# ---------- 3. tripling sectors (Upper/PolynomialSectors.lean) over Z ----------
def tripling_check(a, h):
    W = 3 * h + a - 1
    T = poly(a, W)
    wY = [1 if h <= y < 2 * h + a - 1 else 0 for y in range(W)]
    wZ = [-1 if h + a - 1 <= z < 2 * h + a - 1 else 0 for z in range(a + W - 1)]
    ok = True; G = np.zeros_like(T)
    for x, y, z in zip(*np.nonzero(T)):
        wt = wY[y] + wZ[z]; ok &= wt >= 0
        if wt == 0: G[x, y, z] = 1
    # expected: left C(a,h); middle = swapYZ(C(a,h)) with X reversed; right C(a,h)
    E = np.zeros_like(T); C = poly(a, h)
    for x, j, k in zip(*np.nonzero(C)):
        E[x, j, k] = 1                                   # left: y=j, z=k
        E[x, 2 * h + a - 1 + j, 2 * h + a - 1 + k] = 1   # right
    for x, j, k in zip(*np.nonzero(C)):                  # middle: Y-coordinate k (len a+h-1), Z-coordinate j (len h), X reversed
        E[a - 1 - x, h + k, h + a - 1 + j] = 1
    return ok and np.array_equal(G, E)

if __name__ == '__main__':
    for M, p in [(1, 11), (2, 11), (3, 31), (4, 41), (1, 5), (5, 5 * 0 + 101)]:
        print('separation M=%d p=%d' % (M, p), separation_check(M, p))
    print('determinant a,b<=5:', all(determinant_check(a, b) for a in range(6) for b in range(6)))
    print('tripling a,h in 1..6:', all(tripling_check(a, h) for a in range(1, 7) for h in range(1, 7)))
