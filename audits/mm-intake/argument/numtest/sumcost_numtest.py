# Accounting check for NODE-SUMCOST (auditor's own computation; nothing from the slice is executed).
# Uses only the formulas transcribed from the Lean (file:line in NODE-SUMCOST.md).
from fractions import Fraction as Fr
import math

def per_bundle(bsel, z, b):
    # one subround: selector bits per z-wide bundle (u=b*z bits) vs bits saved per bundle
    # saving: X -> (1-1/(8b))X, X = |E|*b*z  => saved per bundle = z/8
    return Fr(bsel), Fr(z, 8)

print("== per-bundle, one subround: selector bits vs wire bits saved ==")
for b, A in [(1, 4), (3, 50), (10, 10**6)]:
    bsel = math.ceil(math.log2(A))          # b P = clog2 |Fin copies x shapes|
    for z in [1, 8, 64, 2**20]:
        s, g = per_bundle(bsel, z, b)
        print(f"b={b:3d} |menu|={A:8d} bsel={bsel:3d} z={z:8d}  selector={s}  saved={g}  ok={g > s}")

print("\n== trivial rank-one decomposition (menu 4^(b z)): bsel = 2bz ==")
for b in [1, 3]:
    for z in [1, 8, 64]:
        bsel = 2*b*z
        print(f"b={b} z={z}: selector bits/bundle={bsel}, saved={Fr(z,8)}, ok={Fr(z,8) > bsel}")

print("\n== end-to-end per-copy budgets (exponents of 2, per unit J) ==")
# Encoded.lean:461-462, 503-504; Compilation.lean:783-792
for c, e, Pb in [(1, 1, 1), (5, 7, 3), (20, 40, 10)]:
    Q = c + 2; R = Q + 2*c + 10; V = R + c + 5; B = 100*(1 + Pb + V + e)
    lb = math.log2(max(Pb, 1))
    # copies = 2^h * Pb^J * z ; z >= 2^(B J) / (32 * 2^(Q J) * Pb^J)
    short_exp = e + Q - B          # shortBudget/copies <= 32 M 2^(short_exp J)
    long_exp = c + Q - R           # longBudget/copies  <= 32 M 2^(long_exp J)
    target = -1                    # Transfer.correct: X/copies ~ C (1/2)^J M
    print(f"c={c} e={e} Pb={Pb}: B={B}  short/copy exp={short_exp}  long/copy exp={long_exp}  "
          f"target exp={target}  both below target: {short_exp < target and long_exp < target}")
