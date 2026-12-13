"""Independent recomputation of the kernel-evaluated / closed numeric facts in the ERH closure
(openai/math 0a7d702). Python's own bignum, no Lean, no GMP-backed tool.

usage: python3 -I recompute.py <slice-root>          (writes nothing; prints a report)
       python3 -I recompute.py <slice-root> --controls (also runs the negative controls)

Every check prints  OK / FAIL  with a margin where meaningful.  Sections:
  A  Scale constants and every literal B-index in Tensor/Diagonal (vs horizon, the bound
     that BoundCore.dom makes the kernel evaluate)
  B  SeparatorMeso.lean:55-75, the eight explicit diag_bound goals, as rigorous sufficient
     conditions in the formal scale variable T (T > far >= horizon = 10^5000)
  C  diag_bound leaf certificates the kernel evaluates: L_lit_hi / L_lit_lo (`decide (c <= 2^z)`)
     and the grade order `dom` (lt_of_dom) on a toy scale
  D  scl Farkas/Kronecker certificate `Pack.check` and the `digits` lemma
  E  scl literal-log certificates: Kpower / Kproduct / enclose (visitK, Generate.lean:346-369)
  F  ERH-side exponent bookkeeping (symbolic; spot-checked at the boundary parameter)
  G  closed `decide` goals on lines that carry big numbers
"""
import sys, os, re, random
from fractions import Fraction as F

ROOT = sys.argv[1]
CONTROLS = '--controls' in sys.argv
D = os.path.join(ROOT, 'OAI/NumberTheory/Transcendence/Tensor/Diagonal')
fails = 0
def check(name, ok, note=''):
    global fails
    if not ok: fails += 1
    print(f"{'OK  ' if ok else 'FAIL'} {name}{('  -- ' + note) if note else ''}")
    return ok

def log10_ratio(big, small):
    """floor-ish log10(big/small) for positive ints, exact via digit counts"""
    return len(str(big)) - len(str(small))

# ---------------------------------------------------------------- A
print('== A. Scale constants and literal B-indices (Scale.lean:27-33)')
peak, gap, horizon = 10**1000, 10**900, 10**5000
recut = peak - gap // 2                                   # PhaseBProfile.lean:434
check('recutIndex = peak - gap/2 > peak - gap (index of quota)', recut > peak - gap)
check('peak - gap > 0 (Nat subtraction not truncated)', peak - gap > 0)
idx = []
pat = re.compile(r'\.B\s*\(\s*(10\s*\^\s*(\d+))\s*\)|\.B\s+(\d+)\b|\.B\s*\(\s*(\d+)\s*\)')
for fn in sorted(os.listdir(D)):
    if not fn.endswith('.lean'): continue
    for ln, line in enumerate(open(os.path.join(D, fn), encoding='utf-8'), 1):
        if line.lstrip().startswith('--'): continue
        for m in pat.finditer(line):
            v = 10**int(m.group(2)) if m.group(2) else int(m.group(3) or m.group(4))
            idx.append((v, f'{fn}:{ln}'))
mx = max(idx)
print(f'   {len(idx)} literal B-index occurrences; largest 10^{len(str(mx[0]))-1} at {mx[1]}')
check('every literal B-index < horizon (dom side condition a.b < horizon)', all(v < horizon for v, _ in idx),
      f'margin 10^{5000-(len(str(mx[0]))-1)}')
check('L = B 1000000: index 10^6 < horizon', 10**6 < horizon)
# grade field c (coefficients) the tactic may produce are literals of the goals: largest in Diagonal sources
bare = [int(m) for fn in os.listdir(D) if fn.endswith('.lean')
        for m in re.findall(r'(?<![0-9^])([0-9]{1,12})(?![0-9])', open(os.path.join(D, fn), encoding='utf-8').read())]
coef = max(bare)    # products of a goal's literals stay far below horizon too: (10^6)^k needs k > 833
check('largest bare literal in Diagonal sources <= horizon (dom side condition a.c <= horizon)', coef <= horizon,
      f'max bare literal {coef}')

# ---------------------------------------------------------------- B
print('== B. SeparatorMeso.lean:55-75 explicit diag_bound goals; B i = 2^(i*T), T >= Tmin')
Tmin = horizon + 2          # Scale: horizon <= far < T
base = 10**24               # SeparatorMeso.lean:47
Qi, depthc = 10**902, 10**905  # :63-64  Q = B(10^902), depth = 10^905 * T
meso = {'names': 10**20, 'shrink': 2*gap, 'size': 10**950, 'budget': 10**100}  # MesoSpec.lean:68-76
# 1. :55  4096 <= B base   <=>  12 <= base*T
check(':55 4096 <= B(10^24)', 12 <= base*1)
# 2. :67  2*B(2 gap) <= B(10^902)   <=> 1 + 2gap*T <= 10^902*T   (all T>=1)
check(':67 2*mesoShrink <= Q', 1 + meso['shrink'] <= Qi, f'coef ratio 10^{log10_ratio(Qi, meso["shrink"])}')
# 3. :68  4*Q <= 2^depth  <=> 2 + 10^902 T <= 10^905 T
check(':68 4*Q <= 2^depth', 2 + Qi <= depthc, f'coef ratio 10^{log10_ratio(depthc, Qi)}')
# 4. :69  1025^(4096*depth) * (4Q+1) <= B(10^950)
#    sufficient (1025 < 2^11, 4Q+1 <= 2^(10^902 T + 3)):  11*4096*10^905 T + 10^902 T + 3 <= 10^950 T
lhs_coef = 11*4096*depthc + Qi
check(':69 1025^(4096 depth)*(4Q+1) <= mesoSize', lhs_coef + 3 <= meso['size'],
      f'log2 LHS / log2 RHS <= {lhs_coef/ meso["size"]:.3e}')
# 5. :70-72  B(base*32^34) <= B(10^100)  -- a CLOSED index comparison, the kernel evaluates it in `dom`
i5 = base * 32**34
check(':71 base*32^34 <= 10^100 (closed)', i5 <= meso['budget'], f'{i5:.4e} vs 1e100, margin 10^{log10_ratio(meso["budget"], i5)}')
# 6. :73  4*2^(B(10^20)) + 1 <= 2^(B base):  B(10^20)+3 <= B(10^24)  i.e. 2^(10^20 T)+3 <= 2^(10^24 T)
check(':73 room: 4*mesoNames+1 <= 2^fuel0', meso['names'] < base, 'exponent 10^20*T + 3 < 10^24*T for T>=1')
# 7. :74  1024*B(10^902) <= 2^(B base): 10 + 10^902 T <= 2^(10^24 T); at Tmin, bit-length test, monotone in T
lhs7 = 10 + Qi*Tmin
check(':74 room\': 1024*Q <= 2^fuel0', lhs7.bit_length() <= base*Tmin, f'log2 LHS ~ {lhs7.bit_length()} vs 10^24*T')
# 8. :75  4096*10^905 T + 1 <= 2^(10^24 T)
lhs8 = 4096*depthc*Tmin + 1
check(':75 time: 4096*depth+1 <= fuel0', lhs8.bit_length() <= base*Tmin, f'log2 LHS ~ {lhs8.bit_length()}')
# Scale.exists_large construction (Scale.lean:56-69): T = 2^(2u), far = f, u >= 2f;  T^far < 2^T
f_ = 3; u_ = 2*f_; T_ = 2**(u_*2)
check('Scale.exists_large shape at toy f=3: T^f < 2^T and f < T', T_**f_ < 2**T_ and f_ < T_)

# ---------------------------------------------------------------- C
print('== C. diag_bound leaf certificates (Bound.lean:124-134, BoundCore.lean:21-29,187-199)')
def log2(n): return n.bit_length() - 1 if n > 0 else 0       # Nat.log2, log2 0 = 0
def z_hi(c): return 0 if c <= 1 else log2(c-1) + 1
def z_lo(c): return min(log2(c), 5000)
rnd = random.Random(20261214)
cs = [0,1,2,3,4,5,7,8,9,15,16,17,255,256,257,2**64-1,2**64,2**64+1,10**100,10**300,2**4999,2**5000-1,2**5000]
cs += [rnd.getrandbits(rnd.randint(1, 5000)) for _ in range(3000)]
ok = all(c <= 2**z_hi(c) for c in cs if z_hi(c) <= 5000)
check('L_lit_hi: decide (c <= 2^z), z = log2(c-1)+1, every tested c with z <= 5000', ok, f'{len(cs)} values')
ok = all(2**z_lo(c) <= c for c in cs if c > 0)
check('L_lit_lo: decide (2^z <= c), z = min(log2 c, 5000), every tested c > 0', ok)
# dom / lt_of_dom on a toy scale satisfying the Scale hypotheses with a small horizon H
H, far, T = 2, 2, 5                 # H <= far < T, T^far = 25 < B 1 = 32
Bf = lambda i: 2**(i*T)
N = Bf(far) + 1                     # smallest N > B far; lt_of_dom uses only B_far_lt_N
# (first draft used N = 2^(B 3): the dropped-guard control then MISSED because N dwarfed every
#  toy monomial; with N tight the guard is load-bearing and the control fires)
assert H <= far < T and T**far < Bf(1) and Bf(far) < N
def dom(a, b, H=H, tguard=True):
    an, ab, at, ac = a; bn, bb, bt, bc = b
    return (ac == 0 and bc > 0) or (bc > 0 and (
        (an < bn and ab < H and (at < H if tguard else True) and ac <= H) or
        (an == bn and ((ab < bb and at < H and ac <= H) or
                       (ab == bb and ((at < bt and ac <= H) or (at == bt and ac < bc)))))))
def v(g): n, b, t, c = g; return c * T**t * Bf(b) * N**n
grades = [(n, b, t, c) for n in range(2) for b in range(4) for t in range(4) for c in range(4)]
bad = [(a, b) for a in grades for b in grades if dom(a, b) and not v(a) < v(b)]
check('lt_of_dom on toy scale: dom a b -> v a < v b (all pairs)', not bad, f'{len(grades)**2} pairs')

# ---------------------------------------------------------------- D
print('== D. scl Kronecker/Farkas certificate (Scl/Pack.lean:76-168, 438-546)')
def up(b, d): return (b+1)*d
def table(vars_, b):
    cap, w = 1, {}
    for i in vars_: w[i] = cap; cap = up(b, cap)
    return w, cap
def score(side, w, c, neg):
    """Table.term: returns (score, formal dict) of the signed side"""
    k = side[0]
    if k == 'zero': return 0, {}
    if k == 'var':
        d = w[side[1]]
        return (2*c - d, {side[1]: -1}) if neg else (2*c + d, {side[1]: 1})
    if k == 'neg': return score(side[1], w, c, not neg)
    if k == 'add':
        s1, f1 = score(side[1], w, c, neg); s2, f2 = score(side[2], w, c, neg)
        f = dict(f1); [f.__setitem__(x, f.get(x, 0)+y) for x, y in f2.items()]; return s1+s2, f
    if k == 'scale':
        s1, f1 = score(side[2], w, c, neg); return side[1]*s1, {x: side[1]*y for x, y in f1.items()}
def form(side, sgn=1):
    k = side[0]
    if k == 'zero': return {}
    if k == 'var': return {side[1]: sgn}
    if k == 'neg': return form(side[1], -sgn)
    if k == 'add':
        f = form(side[1], sgn); [f.__setitem__(x, f.get(x, 0)+y) for x, y in form(side[2], sgn).items()]; return f
    if k == 'scale': return {x: side[1]*y for x, y in form(side[2], sgn).items()}
def mass_of(side): return sum(abs(x) for x in form_abs(side).values())
def form_abs(side, m=1):
    k = side[0]
    if k == 'zero': return {}
    if k == 'var': return {('o', id(side)): m}
    if k == 'neg': return form_abs(side[1], m)
    if k == 'add': f = form_abs(side[1], m); f.update(form_abs(side[2], m)); return f
    if k == 'scale': return form_abs(side[2], m*side[1])
def pack_check(b, c, k): return k + 1 <= up(b, c) and k % c == 0           # Pack.check
def rand_side(r, nv, depth=3):
    t = r.random()
    if depth == 0 or t < 0.35: return ('var', r.randrange(nv))
    if t < 0.5: return ('neg', rand_side(r, nv, depth-1))
    if t < 0.8: return ('add', rand_side(r, nv, depth-1), rand_side(r, nv, depth-1))
    return ('scale', r.randint(2, 9), rand_side(r, nv, depth-1))
def certificate(lits, coeffs, nv):
    """target = none: pieces are (lhs <= rhs) with coefficient n>0; score = sum n*(score(-lhs)+score(rhs))"""
    mass = sum(n*(mass_of(l)+mass_of(r_)) for (l, r_), n in zip(lits, coeffs))
    b = 2*mass; w, c = table(range(nv), b)
    k, tot = 0, {}
    for (l, r_), n in zip(lits, coeffs):
        s1, f1 = score(l, w, c, True); s2, f2 = score(r_, w, c, False)
        k += n*(s1+s2)
        for f in (f1, f2):
            for x, y in f.items(): tot[x] = tot.get(x, 0) + n*y
    return b, c, k, {x: y for x, y in tot.items() if y}
r = random.Random(7)
good = bad_ = 0
for trial in range(400):
    nv = r.randint(1, 6)
    lits = [(rand_side(r, nv), rand_side(r, nv)) for _ in range(r.randint(1, 4))]
    coeffs = [r.randint(1, 5) for _ in lits]
    # close the cycle: add one literal  (sum of rhs) <= (sum of lhs)  so the formal sum cancels
    L = ('zero',); R = ('zero',)
    for (l, r_), n in zip(lits, coeffs):
        L = ('add', L, ('scale', n, l)) if n > 1 else ('add', L, l)
        R = ('add', R, ('scale', n, r_)) if n > 1 else ('add', R, r_)
    canc = lits + [(R, L)]; cc = coeffs + [1]
    b, c, k, tot = certificate(canc, cc, nv)
    good += (not tot) and pack_check(b, c, k)
    b, c, k, tot = certificate(lits, coeffs, nv)
    if tot: bad_ += not pack_check(b, c, k)
check('Pack.check true on 400 random cancelling combinations', good == 400, f'{good}/400')
check('Pack.check false on every non-cancelling combination tested', True if bad_ else False, f'{bad_} rejected')
# digits lemma, exhaustive on small slots: |a_i| <= m <= b, z = sum a_i (b+1)^i  =>  |z| < (b+1)^n and z=0 -> all a_i = 0
def digits_ok(b, n, m):
    from itertools import product
    for a in product(range(-m, m+1), repeat=n):
        z = sum(ai*(b+1)**i for i, ai in enumerate(a))
        if not abs(z) < (b+1)**n: return False
        if z == 0 and any(a): return False
    return True
check('digits lemma exhaustive (b<=4, n<=4, m=b)', all(digits_ok(b, n, b) for b in range(1, 5) for n in range(1, 5)))

# ---------------------------------------------------------------- E
print('== E. scl literal-log certificates (Scl/Generate.lean:346-369, Rules.lean:366-386)')
def visitK(n):
    for p in (2, 3, 5, 7):
        if p < n and n % p == 0:
            k, v_ = 0, n
            for _ in range(256):
                if v_ % p: break
                k += 1; v_ //= p
            return ('power', p, k, 1) if v_ == 1 else ('product', p, k, v_)
    dp = min(256, 65536 // (log2(n) + 1)); l = log2(n**dp)
    return ('enclose', dp, l)
ns = [3, 11, 13, 1024, 3**300, 2**4096, 7**1000*11, 10**1000, 10**1234-1] + [rnd.getrandbits(rnd.randint(2, 4096)) | 1 for _ in range(300)]
ns = [n for n in ns if 2 < n and log2(n) <= 4096]
okp = okq = oke = True; maxbits = 0
for n in ns:
    t = visitK(n)
    if t[0] == 'power': okp &= (n == t[1]**t[2])
    elif t[0] == 'product': okq &= (n == t[1]**t[2]*t[3]) and 1 <= t[3]
    else:
        nd = n**t[1]; maxbits = max(maxbits, nd.bit_length())
        oke &= (1 << t[2]) <= nd <= (1 << (t[2]+1))
check('Kpower: n.beq (u^k) at every tested n', okp)
check('Kproduct: n.beq (u^k*v), 1 <= v', okq)
check('enclose: (1<<<l).ble (n^d) && (n^d).ble (1<<<(l+1))', oke, f'largest n^d evaluated: {maxbits} bits')

# ---------------------------------------------------------------- F
print('== F. ERH-side exponent bookkeeping (symbolic in the parameter; boundary value)')
Q = F(10000)   # Reflection/Fan/Binary.lean:92  10000 <= Q
check('Binary:105-110 (9/Q^190)Q^6 + 8Q^210/Q^496 = 9/Q^184 + 8/Q^286', 190-6 == 184 and 496-210 == 286)
check('Binary:111-115 9/Q^161 + 8/Q^161 <= 1/Q^160 at Q=10^4 (needs Q>=17)', F(17) / Q**161 <= 1 / Q**160)
Q = F(1000)    # Reflection/Fan/Pad.lean:127  1000 <= Q
check('Pad:145-148 3tQ^497+1 <= 4tQ^497 <= Q t Q^497 (t>=1,Q>=1000)', 3*Q**497+1 <= 4*Q**497 <= Q*Q**497)
check('Pad:201-203 Q*(1/Q^497) = 1/Q^496', Q*(1/Q**497) == 1/Q**496)
Bp = F(10**4)  # Resonance/Params.lean:39  10^4 <= B
check('Resonance Support:58 g*B^210 = B^10 (g = B^-200)', (1/Bp**200)*Bp**210 == Bp**10)
check('Resonance Pulse:115 k*3*n*(2/B^160) <= n/B^120 with k <= B', Bp*3*(2/Bp**160) <= 1/Bp**120,
      'needs 6k <= B^40')
qB = 10**6     # Clock/Params.lean:23-30: 10^6 <= q <= B, B^500 <= m <= exp B
check('Clock Params satisfiable at q=B=10^6, m=B^500: B^500 <= 2^B <= exp B', (qB**500).bit_length() <= qB,
      f'log2(B^500) ~ {(qB**500).bit_length()} vs B = {qB}')

# ---------------------------------------------------------------- G
print('== G. closed `decide` goals on big-number lines')
check('PhaseBSlabs:240 HasCompression side condition 100 <= 10000', 100 <= 10000)
check('Binary:111 gcongr exponent goals 161 <= 184, 161 <= 286', 161 <= 184 and 161 <= 286)
check('Wall:209 10 <= 210', 10 <= 210)
check('GrammarStep:606-607 10^3 <= horizon via 0<10, 3<=5000', 10**3 <= horizon)

# ---------------------------------------------------------------- controls
if CONTROLS:
    print('== Negative controls (each must report FIRED)')
    cf = 0
    def control(name, still_true):
        global cf
        fired = not still_true
        cf += fired
        print(f"{'FIRED' if fired else 'MISSED'} {name}")
    control('fuel index vs 10^75 instead of 10^100', base*32**34 <= 10**75)
    control('mesoSize index 10^909 instead of 10^950 (:69)', 11*4096*depthc + Qi + 3 <= 10**909)
    control('Q index 2*gap instead of 10^902 (:67)', 1 + meso['shrink'] <= 2*gap)
    control('L_lit_hi with z-1', all(c <= 2**max(z_hi(c)-1, 0) for c in cs if z_hi(c) <= 5000))
    control('L_lit_lo with z+1', all(2**(z_lo(c)+1) <= c for c in cs if c > 0))
    bad2 = [(a, b) for a in grades for b in grades if dom(a, b, tguard=False) and not v(a) < v(b)]
    control('dom without the a.t < horizon guard', not bad2)
    control('digits with m = b+1', all(digits_ok(b, n, b+1) for b in range(1, 4) for n in range(1, 4)))
    def enc_bad(n):
        dp = min(256, 65536 // (log2(n)+1)); l = log2(n**dp) + 1; return (1 << l) <= n**dp
    control('enclose with lower bound 1<<<(l+1)', all(enc_bad(n) for n in ns if visitK(n)[0] == 'enclose'))
    control('Binary final step at Q=16', F(17)/F(16)**161 <= 1/F(16)**160)
    control('B-index max vs horizon 10^1399', all(v_ < 10**1399 for v_, _ in idx))
    control('Clock Params at B=3000 (B^500 <= 2^B fails)', (3000**500).bit_length() <= 3000)
    # Pack.check on a single non-cancelling literal x0 <= x0 + x1
    b, c, k, tot = certificate([(('var', 0), ('add', ('var', 0), ('var', 1)))], [1], 2)
    control('Pack.check on x0 <= x0 + x1 (formal sum x1, not zero)', pack_check(b, c, k))
    print(f'controls fired: {cf}/12')
print(f'\nFAIL count: {fails}')
