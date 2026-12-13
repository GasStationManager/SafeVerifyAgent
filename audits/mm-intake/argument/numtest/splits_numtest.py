"""Numerical test of the spectral-distance claims behind `six_gap` / `busemann` /
`unique_midpoint` / `square` / `six_site` on the KNOWN spectral points.

Written by the auditor (not from the audited source). Pure python3 -I, exact
rational arithmetic (fractions) throughout; a tiny two-phase simplex (Bland) is
included for the LPs.

Sites (CubeGadget.lean:16-18): 0=A 1=B 2=C 3=D 4=M 5=N.
Demand: EPR(A,B) * EPR(C,D).  Supply edges (sixPair):
  AC, AM, CM, DN, BC, BN, CN, DM.
For a spectral point f, d(i,j) = log2 f(wire i j 2)  (Transport.lean:483-484).

Known spectral points tested:
  gauge (flattening rank across S|S^c): d = cut semimetric delta_S  (every field)
  quantum functional F^theta (over C):  d(i,j) = theta_i + theta_j, i != j
Mixtures of cuts are NOT spectral points; tested only to see whether the
inequalities are preserved under convex combination.
"""
from fractions import Fraction as Fr
from itertools import product, combinations
import random

SITES = range(6)
NAME = "ABCDMN"
PAIRS = [(0, 2), (0, 4), (2, 4), (3, 5), (1, 2), (1, 5), (2, 5), (3, 4)]
DEM = [(0, 1), (2, 3)]


def cut_metric(S):
    return lambda i, j: Fr(1) if ((i in S) != (j in S)) else Fr(0)


def star_metric(th):
    return lambda i, j: Fr(0) if i == j else th[i] + th[j]


def all_cuts(n=6):
    # nontrivial bipartitions, each once (S contains site 0)
    out = []
    for mask in range(1, 2 ** n - 1):
        if mask & 1:
            out.append(frozenset(i for i in range(n) if mask >> i & 1))
    return out


# ---------------------------------------------------------------- the claims
def six_gap_slack(d):
    """six_gap: exists i, f(demand) < f(supply_i)^4, i.e.
    d(A,B)+d(C,D) < 4 * max_i d(sixPair i).  Returns 4*max - lhs (must be > 0)."""
    lhs = d(0, 1) + d(2, 3)
    return 4 * max(d(a, b) for a, b in PAIRS) - lhs


def gap_threshold(d):
    """smallest exponent e with lhs < e*max (None if max==0)."""
    m = max(d(a, b) for a, b in PAIRS)
    return None if m == 0 else (d(0, 1) + d(2, 3)) / m


def busemann_violations(d, pts, ugrid=(Fr(-3), Fr(-1), Fr(0), Fr(1, 3), Fr(1, 2), Fr(1), Fr(2), Fr(7))):
    """Transport.lean:838-842: d(a,c)=u d(a,b), d(c,b)=(1-u)d(a,b),
    d(s,x)=u d(s,t), d(x,t)=(1-u)d(s,t)  ==>  d(c,x) <= (1-u)d(a,s)+u d(b,t).
    u is an arbitrary real; when d(a,b)>0 it is forced, else free."""
    viol, checked = [], 0
    for a, b, c, s, t, x in product(pts, repeat=6):
        def us(p, q, r):
            D = d(p, q)
            if D > 0:
                u = d(p, r) / D
                return [u] if d(r, q) == (1 - u) * D else []
            return list(ugrid) if d(p, r) == 0 and d(r, q) == 0 else []
        U1, U2 = us(a, b, c), us(s, t, x)
        cand = set(U1) & set(U2)
        # if one side is free and the other forced, the forced value is admissible
        if d(a, b) == 0 and U1 and U2 and d(s, t) > 0:
            cand = set(U2)
        if d(s, t) == 0 and U1 and U2 and d(a, b) > 0:
            cand = set(U1)
        for u in cand:
            checked += 1
            if d(c, x) > (1 - u) * d(a, s) + u * d(b, t):
                viol.append((a, b, c, s, t, x, u))
    return viol, checked


def unique_midpoint_violations(d, pts):
    v = []
    for a, b, c, x in product(pts, repeat=4):
        D = d(a, b)
        if d(a, c) == D / 2 and d(c, b) == D / 2 and d(a, x) == D / 2 and d(x, b) == D / 2:
            if d(c, x) != 0:
                v.append((a, b, c, x))
    return v


def triangle_ok(d, pts):
    return all(d(a, c) <= d(a, b) + d(b, c) for a, b, c in product(pts, repeat=3))


def square_ratios(d, pts):
    """CubeGadget.lean:238-243 (`square`): exists kappa<2 with
    d(a,c)^2+d(b,d)^2 <= kappa*(sum of four sides^2); and the linear form
    (placed_bound, 133-139): d(a,c)+d(b,d) <= (4-1/b)*max side.
    Returns (max quadratic ratio, max linear ratio)."""
    q = l = Fr(0)
    for a, b, c, e in product(pts, repeat=4):
        sides = [d(a, b), d(b, c), d(c, e), d(e, a)]
        diag2 = d(a, c) ** 2 + d(b, e) ** 2
        ss = sum(s * s for s in sides)
        if ss > 0:
            q = max(q, diag2 / ss)
        m = max(sides)
        if m > 0:
            l = max(l, (d(a, c) + d(b, e)) / m)
        elif d(a, c) + d(b, e) > 0:
            return None
    return q, l


# --------------------------------------------------------------- exact simplex
def simplex_min(c, A_ge, b_ge, A_eq=(), b_eq=()):
    """min c.x  s.t. A_ge x >= b_ge, A_eq x = b_eq, x >= 0  (exact, Bland)."""
    n = len(c)
    rows, rhs, kinds = [], [], []
    for r, bb in zip(A_ge, b_ge):
        rows.append([Fr(v) for v in r]); rhs.append(Fr(bb)); kinds.append('ge')
    for r, bb in zip(A_eq, b_eq):
        rows.append([Fr(v) for v in r]); rhs.append(Fr(bb)); kinds.append('eq')
    m = len(rows)
    nsur = sum(1 for k in kinds if k == 'ge')
    N = n + nsur + m  # vars: x, surplus, artificial
    T = []
    si = 0
    for i in range(m):
        row = rows[i] + [Fr(0)] * nsur + [Fr(0)] * m
        if kinds[i] == 'ge':
            row[n + si] = Fr(-1); si += 1
        if rhs[i] < 0:
            row = [-v for v in row]; rhs[i] = -rhs[i]
        row[n + nsur + i] = Fr(1)
        T.append(row + [rhs[i]])
    basis = [n + nsur + i for i in range(m)]

    def run(cost, allowed):
        while True:
            # reduced costs
            cb = [cost[j] for j in basis]
            enter = None
            for j in range(N):
                if j in basis or not allowed(j):
                    continue
                rc = cost[j] - sum(cb[i] * T[i][j] for i in range(m))
                if rc < 0:
                    enter = j; break
            if enter is None:
                return
            best, leave = None, None
            for i in range(m):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                        best, leave = ratio, i
            if leave is None:
                raise ValueError("unbounded")
            pv = T[leave][enter]
            T[leave] = [v / pv for v in T[leave]]
            for i in range(m):
                if i != leave and T[i][enter] != 0:
                    f = T[i][enter]
                    T[i] = [vi - f * vl for vi, vl in zip(T[i], T[leave])]
            basis[leave] = enter

    cost1 = [Fr(0)] * (n + nsur) + [Fr(1)] * m
    run(cost1, lambda j: True)
    if sum(T[i][-1] for i in range(m) if basis[i] >= n + nsur) != 0:
        return None, None  # infeasible
    # drive zero-level artificials out of the basis (else phase 2 can raise them)
    for i in range(m):
        if basis[i] >= n + nsur:
            piv = next((j for j in range(n + nsur) if T[i][j] != 0), None)
            if piv is None:
                continue  # redundant row
            pv = T[i][piv]
            T[i] = [v / pv for v in T[i]]
            for k in range(m):
                if k != i and T[k][piv] != 0:
                    f = T[k][piv]
                    T[k] = [vk - f * vi for vk, vi in zip(T[k], T[i])]
            basis[i] = piv
    cost2 = [Fr(v) for v in c] + [Fr(0)] * (nsur + m)
    run(cost2, lambda j: j < n + nsur)
    x = [Fr(0)] * N
    for i in range(m):
        x[basis[i]] = T[i][-1]
    return sum(Fr(c[j]) * x[j] for j in range(n)), x[:n]


# ---------------------------------------------------------------------- main
def main():
    random.seed(20261213)
    cuts = all_cuts()
    print("== (a) gauge points: all", len(cuts), "nontrivial bipartitions of {A,B,C,D,M,N} ==")
    worst = None
    for S in cuts:
        d = cut_metric(S)
        sl = six_gap_slack(d)
        assert triangle_ok(d, SITES)
        th = gap_threshold(d)
        if worst is None or sl < worst[0]:
            worst = (sl, S)
        if sl <= 0:
            print("  SIX_GAP VIOLATION at cut", "".join(NAME[i] for i in sorted(S)))
    print("  min over cuts of 4*max_e d_e - (d_AB+d_CD) =", worst[0],
          "at S =", "".join(NAME[i] for i in sorted(worst[1])))
    print("  max over cuts of (d_AB+d_CD)/max_e d_e =",
          max(gap_threshold(cut_metric(S)) for S in cuts), "(six_gap needs < 4)")
    bv = sum(len(busemann_violations(cut_metric(S), SITES)[0]) for S in cuts)
    bc = sum(busemann_violations(cut_metric(S), SITES)[1] for S in cuts)
    print("  busemann: instances checked =", bc, " violations =", bv)
    mv = sum(len(unique_midpoint_violations(cut_metric(S), SITES)) for S in cuts)
    print("  unique_midpoint violations =", mv)
    sq = [square_ratios(cut_metric(S), SITES) for S in cuts]
    print("  square: max quadratic ratio =", max(r[0] for r in sq),
          "(needs <=kappa<2); max linear ratio =", max(r[1] for r in sq), "(needs <4)")
    # midpoint structure of cuts
    print("  note: a cut takes values in {0,1}; a geodesic a-c-b with d(a,b)=1 forces"
          " c==a or c==b (u in {0,1}), so Busemann/unique-midpoint hold trivially.")

    print("\n== (b) quantum functionals (over C): d(i,j)=theta_i+theta_j ==")
    thetas = []
    for k in range(6):
        thetas.append([Fr(1) if i == k else Fr(0) for i in SITES])
    for i, j in combinations(SITES, 2):
        thetas.append([Fr(1, 2) if t in (i, j) else Fr(0) for t in SITES])
    for T3 in combinations(SITES, 3):
        thetas.append([Fr(1, 3) if t in T3 else Fr(0) for t in SITES])
    thetas.append([Fr(1, 6)] * 6)
    for _ in range(60):
        w = [random.randint(0, 12) for _ in SITES]
        if sum(w) == 0:
            continue
        thetas.append([Fr(v, sum(w)) for v in w])
    mins = None
    bvs = bcs = mvs = 0
    qmax = lmax = Fr(0)
    thr = Fr(0); thr_at = None
    for th in thetas:
        d = star_metric(th)
        assert triangle_ok(d, SITES)
        sl = six_gap_slack(d)
        if mins is None or sl < mins[0]:
            mins = (sl, th)
        g = gap_threshold(d)
        if g is not None and g > thr:
            thr, thr_at = g, th
        v, c = busemann_violations(d, SITES)
        bvs += len(v); bcs += c
        mvs += len(unique_midpoint_violations(d, SITES))
        q, l = square_ratios(d, SITES)
        qmax, lmax = max(qmax, q), max(lmax, l)
    print("  thetas tested:", len(thetas), "(all vertices, all pair/triple-uniform, uniform, 60 random)")
    print("  min six_gap slack =", mins[0], "at theta =", [str(x) for x in mins[1]])
    print("  max (d_AB+d_CD)/max_e d_e =", thr, "at theta =", [str(x) for x in thr_at])
    print("  busemann: instances checked =", bcs, " violations =", bvs)
    print("  unique_midpoint violations =", mvs)
    print("  square: max quadratic ratio =", qmax, "; max linear ratio =", lmax)

    # exact LP for the star family: max (thA+thB+thC+thD) s.t. th_u+th_v <= 1 on edges
    # (homogeneous; ratio = optimum).  variables th0..th5 >= 0.
    A = [[-(1 if k in e else 0) for k in SITES] for e in PAIRS]
    b = [-1] * len(PAIRS)
    val, x = simplex_min([-1, -1, -1, -1, 0, 0], A, b)
    print("  exact LP: sup over theta of (d_AB+d_CD)/max_e d_e =", -val,
          "attained at theta ~", [str(v) for v in x], "(< 4: six_gap holds strictly;",
          "= 3 means exponent 3 would FAIL for this point)")

    print("\n== (c) mixtures of cuts (NOT spectral points) ==")
    # graph metric of the supply graph
    INF = 99
    g = [[0 if i == j else INF for j in SITES] for i in SITES]
    for a, bb in PAIRS:
        g[a][bb] = g[bb][a] = 1
    for k in SITES:
        for i in SITES:
            for j in SITES:
                g[i][j] = min(g[i][j], g[i][k] + g[k][j])
    print("  supply-graph metric: d_AB =", g[0][1], " d_CD =", g[2][3],
          " all edges = 1  -> (d_AB+d_CD)/max_e = 4: six_gap FAILS (equality)")
    # is it a nonnegative combination of cut metrics?  LP feasibility
    prs = list(combinations(SITES, 2))
    Aeq = [[1 if ((i in S) != (j in S)) else 0 for S in cuts] for i, j in prs]
    beq = [g[i][j] for i, j in prs]
    val, lam = simplex_min([1] * len(cuts), [], [], Aeq, beq)
    if val is not None:
        assert all(sum(r * l for r, l in zip(row, lam)) == bb for row, bb in zip(Aeq, beq)), "LP residual"
    if val is None:
        print("  supply-graph metric is NOT in the cut cone")
    else:
        sup = [("".join(NAME[i] for i in sorted(S)), str(l)) for S, l in zip(cuts, lam) if l]
        print("  supply-graph metric IS a nonnegative combination of cuts (total weight",
              val, "):", sup)
        print("  => the normalized mixture of gauge points violates six_gap; the",
              "inequality is NOT preserved under convex combinations.")
    # l1 square on 4 points (two cuts): violates unique_midpoint and busemann
    S1, S2 = frozenset({0, 1}), frozenset({0, 3})  # a=0,b=1,c=2,d=3 on a 4-cycle
    d = lambda i, j: cut_metric(S1)(i, j) + cut_metric(S2)(i, j)
    print("  l1 square (cut{a,b}+cut{a,d}) on a,b,c,d: d(a,c)=", d(0, 2), " d(b,d)=", d(1, 3),
          " sides=", [d(0, 1), d(1, 2), d(2, 3), d(3, 0)])
    print("    unique_midpoint violations:", len(unique_midpoint_violations(d, range(4))),
          " busemann violations:", len(busemann_violations(d, range(4))[0]),
          " square ratios:", square_ratios(d, range(4)))

    print("\n== Task 4: cut (gauge) test of six_site's packet ==")
    # demand per unit b: 1 wire AB, 1 wire CD.  A single term h must satisfy, for
    # every cut S:  sum_{e in delta(S)} h_e >= dem_S.
    for S in cuts:
        dem = sum(1 for a, bb in DEM if (a in S) != (bb in S))
        cap = [e for e in range(8) if (PAIRS[e][0] in S) != (PAIRS[e][1] in S)]
        assert dem == 0 or cap, "cut separates a demand with no supply edge"
    print("  every cut separating a demand pair crosses >= 1 supply edge: OK")
    tight = []
    for S in cuts:
        dem = sum(1 for a, bb in DEM if (a in S) != (bb in S))
        ncap = sum(1 for e in range(8) if (PAIRS[e][0] in S) != (PAIRS[e][1] in S))
        if dem:
            tight.append((Fr(ncap, dem), "".join(NAME[i] for i in sorted(S)), dem, ncap))
    tight.sort()
    print("  tightest cuts (supply edges crossing / demand pairs crossing):",
          [(str(r), s, dm, nc) for r, s, dm, nc in tight[:6]])
    print("  per-cut, a term needs only dem_S*b <= 2b < 4b units on one crossing edge,",
          "so a finite menu H with sum h < 4b passes EVERY gauge point (no refutation possible).")
    A = [[1 if (PAIRS[e][0] in S) != (PAIRS[e][1] in S) else 0 for e in range(8)] for S in cuts]
    b = [sum(1 for a, bb in DEM if (a in S) != (bb in S)) for S in cuts]
    val, h = simplex_min([1] * 8, A, b)
    assert all(sum(r * x for r, x in zip(row, h)) >= bb for row, bb in zip(A, b))
    At = [[-A[k][e] for k in range(len(A))] for e in range(8)]
    dval, y = simplex_min([-v for v in b], At, [-1] * 8)
    assert all(sum(At[e][k] * y[k] for k in range(len(A))) >= -1 for e in range(8))
    print("  dual certificate: cut weights y_S with sum_S y_S dem_S =", -dval,
          "and every supply edge covered <= 1:",
          [("".join(NAME[i] for i in sorted(S)), str(v)) for S, v in zip(cuts, y) if v])
    print("  single-term LP  min sum h  s.t. all cut conditions  =", val,
          " h =", {NAME[PAIRS[e][0]] + NAME[PAIRS[e][1]]: str(h[e]) for e in range(8) if h[e]})
    print("    (= routing cost 4: Hu's two-commodity theorem; so the menu H MUST mix terms",
          "that each fail some cut -- the saving lives entirely in the direct sum)")
    # quantum functional constraint for a single term: vertex loads >= demand loads
    A = [[1 if v in PAIRS[e] else 0 for e in range(8)] for v in SITES]
    b = [1, 1, 1, 1, 0, 0]
    val, h = simplex_min([1] * 8, A, b)
    print("  single-term LP against all quantum functionals (vertex loads >= 1 at A,B,C,D) =", val)

    print("\n== square placement (CubeGadget.lean:264: M->a, N->c) ==")
    # 4-cycle a,b,c,d, demand diagonals ac,bd; supply sides with AC,CM->ab ; BC,CN->bc ; DN->cd; DM->da
    sq_pairs = [(0, 1), (0, 0), (1, 0), (3, 2), (2, 1), (2, 2), (1, 2), (3, 0)]
    cuts4 = [frozenset(s) for s in ({0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3})]
    A = [[1 if (p in S) != (q in S) else 0 for p, q in sq_pairs] for S in cuts4]
    b = [sum(1 for p, q in [(0, 2), (1, 3)] if (p in S) != (q in S)) for S in cuts4]
    val, h = simplex_min([1] * 8, A, b)
    print("  single-term LP on the 4-cycle (crossing diagonals from sides) =", val,
          "; per-cut need <= 2")


if __name__ == "__main__":
    main()
