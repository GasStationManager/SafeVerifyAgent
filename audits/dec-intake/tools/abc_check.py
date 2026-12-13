"""Check EffectiveABC.lean's explicit constants against known high-quality abc triples.
Computes quality, ratio c/rad^(1+d) and log2 log2 log2 of cutoff(d) = 3^(2^((2^((2^ceil(64000/eta))^50))^3)),
eta = d/(1+2d). Error directions: radicals by trial division (exact for these sizes);
the cutoff is handled only through iterated logs, never evaluated."""
import math
def rad(n):
    r=1;p=2
    while p*p<=n:
        if n%p==0:
            r*=p
            while n%p==0:n//=p
        p+=1
    return r*(n if n>1 else 1)
triples=[(2,3**10*109,23**5),(11**2,3**2*5**6*7**3,2**21*23),(19*1307,7*29**2*31**8,2**8*3**22*5**4),
         (283,5**11*13**2,2**8*3**8*17**3),(1,2*3**7,5**4*7),(7**3,3**10,2**11*29),(1,1,2),(1,8,9)]
for a,b,c in triples:
    assert a+b==c and math.gcd(a,b)==1, (a,b,c)
    r=rad(a*b*c); q=math.log(c)/math.log(r)
    print(f"a={a} b={b} c={c} rad={r} quality={q:.4f}  c/rad^1.01={c/r**1.01:.3g}  c/rad^1.5={c/r**1.5:.3g}")
for d in [0.01,0.1,0.5,1,2]:
    eta=d/(1+2*d); w=math.ceil(64000/eta)        # wittLength = 2^w
    # digitCount = 2^((2^w)^50) = 2^(2^(50w)); heightThreshold = 2^(digitCount^3) = 2^(2^(3*2^(50w)))
    # cutoff = 3^heightThreshold.  log2 log2 log2 log2 cutoff ~ log2(3*2^(50w)) = 50w+log2 3
    print(f"delta={d}: eta={eta:.4f}  ceil(64000/eta)={w}  log2^4(cutoff) ~ {50*w+math.log2(3):.1f}")
# Any triple with c < cutoff satisfies explicit_abc_bound trivially (rad >= 1).
print("ratio(1,1,2) at delta=1:",2/2**2)
