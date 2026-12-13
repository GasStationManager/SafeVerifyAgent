# NODE-UPPER: the upper bound ω ≤ 9/4 (`character_bound` and its subtree)

Paths are relative to `slice/OAI/LinearAlgebra/` (for example `MatrixExponent/Upper/Separation.lean`).
Nothing in the slice was compiled or executed. "Lean says" means the source text says it. "I infer" marks my own reading. "Mine" marks my own computations. The scripts are in `numtest/`, they were run with `python3 -I`, and their outputs are saved next to them.

Bottom line: I found no counterexample and no gap. All three explicit degenerations on the route pass a brute-force re-check. Every inequality on the route holds at every known spectral point I tested, and it is often an equality there. The argument is short and elementary apart from the Strassen duality it uses. It still claims a result far beyond the literature (published bound ω < 2.3713), so it needs an expert reading. See §4 and §6.

---

## 1. Statement

### 1.1 The objects, unfolded

**Field.** `Coeff := candidate.carrier` (MatrixExponent/Coefficients.lean:43-46). It is an algebraically closed field `K : Type`, chosen by `Classical.epsilon` as a counterexample to `Fulfills K` if one exists. `closed_laws` (Coefficients.lean:48-52) turns `Fulfills Coeff` into `Fulfills K` for every algebraically closed `K : Type`. The whole Upper subtree works over this one opaque field of unknown characteristic.

**Tensor.** `Tensor K X Y Z := X → Y → Z → K` (MatrixMultiplication/Tensor/ComplexTensor.lean:16).
- `Tensor.restrict A B C T (x',y',z') = Σ_{x,y,z} A x' x · B y' y · C z' z · T x y z` (ComplexTensor.lean:31-35). The three maps are arbitrary linear maps on the legs.
- `product` is the Kronecker product (line 41-43). `directSum` is the block-diagonal sum (line 45-47). `power` is the n-fold Kronecker power (line 49-51).

**Restriction.** `CoefficientTensor.Restricts A B :⟺ ∃ a b c, B = restrict a b c A` (Upper/Tensor/Base.lean:27-30). This is Strassen's restriction A ≥ B. `LocalTensor.orbit T` is the set of all restrictions of T (MatrixExponent/LocalTensor.lean:10-12).

**Semiring.** `TensorClass` is the quotient of finite tensors over `Coeff` by mutual restriction (Base.lean:122-123). Its order is `[A] ≤ [B] :⟺ B restricts to A` (Base.lean:159-164). The operations (Upper/Tensor/Semiring.lean:24-40) are:
- `+` is the block sum;
- `*` is the Kronecker product;
- `0` is the empty tensor;
- `1` is the 1×1×1 tensor `⟨1⟩`.

`CommSemiring TensorClass` is at Semiring.lean:180. This is Strassen's semiring of tensors over an algebraically closed field.

**Spectral point.** `Character := {toHom : TensorClass →+* ℝ≥0, monotone' : Monotone toHom}` (Semiring.lean:229-231). It is additive under ⊕, multiplicative under ⊗, sends ⟨1⟩ to 1, and is monotone under restriction. This is exactly Strassen's asymptotic spectrum Δ(Coeff) for all finite 3-tensors over `Coeff`.

Monotonicity under **degeneration** is proved, not assumed, in `Character.polynomial_constant_le` (Upper/Character/Degeneration.lean:70-93). The setup is a polynomial family P(t) with P(t) ∈ orbit(T) for every t ≠ 0, P(0) = D and deg ≤ K. Then D^{⊗j} is a restriction of (Kj+1)·T^{⊗j} (`polynomial_power_mem_restrictionOrbit`, Upper/SeparationInterpolation.lean:151-160, which interpolates at Kj+1 distinct nonzero nodes and needs an infinite field). So f(D)^j ≤ (Kj+1)·f(T)^j, and `le_of_pow_le_linear_mul_pow` (Degeneration.lean:30-32, two Bernoulli inequalities) gives f(D) ≤ f(T). This is the standard Bini/Strassen interpolation argument, and no continuity is assumed. I read the statement and the top-level proof; I did not open the interpolation internals.

**The exponents pX, pY, pZ.**
- dotX(n) := `dotXCoeff n : Tensor Coeff Unit (Fin n) (Fin n)`, with value 1 iff y = z (Upper/Character/Dots.lean:23-24). This is ⟨1⟩ ⊗ (identity pairing of Y and Z), i.e. the tensor x·Σ_u y_u z_u, a 1×1×n-type matrix product. dotY and dotZ are defined the same way (Dots.lean:26-30).
- `dotX n * dotY n * dotZ n = square n` (Dots.lean:229). Here `square n` = ⟨n,n,n⟩.
- `exists_dotX_power` (Upper/Character/DotsPower.lean:19-21): n ↦ f(dotX n) is multiplicative, monotone, and between 1 and n, so f(dotX n) = n^{p} for a unique p ∈ [0,1].
- `pX` is that p, chosen with `Classical.choose` (DotsPower.lean:55). pY and pZ are defined the same way.
- `square_value_eq_rpow` (DotsPower.lean:89-90): f(⟨n,n,n⟩) = n^{pX+pY+pZ}.

In Strassen's language, pX+pY+pZ is the ω-value of the spectral point. The duality below says ω = max over f of pX+pY+pZ.

**Polynomial multiplication tensor.** `polynomialTensor a b : Tensor Coeff (Fin a) (Fin b) (Fin (a+b−1))`, with value 1 iff i + j = k (Upper/PolynomialTensor.lean:24-26). Write C(a,b) for it.
- It is full (untruncated) polynomial multiplication, not F[x]/(x^n) and not a cyclic group algebra.
- Its X leg is the first factor (length a), its Y leg is the second factor (length b), and its Z leg is the product.
- Its rank is ≤ a+b−1 by evaluation and interpolation (PolynomialTensor.lean:56-57; this needs a+b−1 distinct nonzero field elements).

### 1.2 The node

```lean
theorem character_bound (f : Character) (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    4 * (f.pX * B * C + f.pY * A * C + f.pZ * A * B) ≤ ((A : ℝ) + B + C) ^ 2
```
(MatrixExponent/Rectangle/Poly.lean:97-98)

In words: every point of the asymptotic spectrum of tensors over an algebraically closed field satisfies 4(pX·BC + pY·AC + pZ·AB) ≤ (A+B+C)² for all positive integers A, B, C. At A = B = C = 1 this gives pX+pY+pZ ≤ 9/4.

Through duality the node becomes the following (`coeff_discrete`, Rectangle/CharacterRank.lean:106-113, which instantiates h f B C A):
- `DiscreteBound Coeff`: exponent(AB, AC, BC) ≤ (A+B+C)²/4 (Coefficients.lean:30-32).
- In particular ω(Coeff) ≤ 9/4.

### 1.3 The duality actually used

`exponent_le_of_characters` (CharacterRank.lean:71-104): if b·pX + a·pY + c·pZ ≤ s for every Character, then exponent Coeff a b c ≤ s.

The proof:
1. `price_gap` gives n and r with 8n^s < r < n^{exponent}.
2. For every character, f(dotX(⌈n^b⌉)·dotY(⌈n^a⌉)·dotZ(⌈n^c⌉)) ≤ 8n^{b pX + a pY + c pZ} < r = f(⟨r⟩).
3. `Spectrum.strictComparison` (Spectrum/Comparison.lean:215) then gives M^p ≤ C·⟨r⟩^p in the restriction order.
4. That is a rank bound, which contradicts the choice of r (`exponent_lt_of_rank`).

`strictComparison` is Strassen's Vergleichssatz / Positivstellensatz for a preordered commutative semiring, in the following form. Assume:
- + and × are monotone;
- 0 ≤ a for every a;
- a ≠ 0 implies 1 ≤ a;
- every a is ≤ some natural number;
- y ≠ 0.

Then: if f(x) < f(y) for every monotone semiring hom f into ℝ≥0, there is a constant C with x^r ≤ C·y^r for all r. This is the standard theorem in the form of Strassen 1988, Zuiddam's thesis and Fritz's abstract Vergleichsstellensätze. I read the statement and the top-level proof (Comparison.lean:195-260: a quotient by a congruence, then `exists_nnreal_character_of_nonempty_stateSet` and `catalyst_of_no_state`). I did not open the two TensorSpectrum lemmas.

On the square route only this direction is used. The other direction (`score_le_exponent`, Rectangle/Support.lean:56) and the "maximum is attained" statement (`Rectangle.support`, Support.lean:111) belong to the rectangular and lower-bound routes. The upper route `MatrixExponent.upper_bound` (MatrixExponent/UpperBound.lean:44-47) is `discrete_bound F 1 1 1`.

The asymptotic rank on this route is the rank-based `exponent`, via `exponent_lt_iff_rank` (MatrixExponent/FieldExtension.lean:72-87). It is not a separate asymptotic-rank object.

---

## 2. Argument (paper proof of `character_bound`)

Fix a spectral point f. For each of the six leg permutations π, f∘π is again a spectral point (`permuted`). Its exponents are the permuted triple: `permuted_pX` (Upper/Character/PermutationPowers.lean:57-58) gives (f.permuted i).pX = [pX,pY,pX,pY,pZ,pZ]_i.

### Step A: charged separation (the engine)

Let A_1,…,A_M be tensors with the same X space. Define

  shared(A) := Σ_h A_h,

where the X leg is common and the Y and Z legs are tagged by h (Upper/Separation.lean:29-31: value A_h(x,y,z) if the Y-tag equals the Z-tag h, and 0 otherwise).

**Claim** (`finite_charged_separation`, Separation.lean:273-280): 5M copies of shared(A) degenerate, with a degree ≤ (M−1)² family, to ⊕_h A_h ⊗ dotX(M) (`separated`, Separation.lean:38-41).

The construction:
- **Fourier copies.** The source index r ∈ [5M] is the copy number. The local maps (Separation.lean:98-112) are:
  - X: (g,x) ↦ Σ_r ζ^{2rg} e_{r,x};
  - Y: (h,y,u) ↦ Σ_r ζ^{r(u−h)} e_{r,h,y};
  - Z: (h,z,v) ↦ Σ_r w_r ζ^{−r(v+h)} e_{r,h,z}.

  Summing over the copies gives Σ_r w_r ζ^{r·φ} with phase φ = u − v + 2(g−h) (Separation.lean:45-46). With the weights of `Fourier.exists_weights` this average is δ_{φ,0} for |φ| < 3M (Separation.lean:121-126). So the restriction is exactly `projected`: the A_h-block survives at (g; h,u; h,v) iff u − v = 2(h−g) (Separation.lean:114-118).
- **Quadratic weights.** Scale by t^{g²} on X, t^{hu−h²} on Y and t^{−hv} on Z (Separation.lean:219-225). On the projected support the total exponent is g² − h² + h(u−v) = (g−h)² ≥ 0 (Separation.lean:229-246). As t → 0 only g = h survives, and then u = v. That is exactly ⊕_h A_h ⊗ (identity pairing on u), i.e. ⊕_h A_h ⊗ dotX(M) (Separation.lean:181-206).

Consequence (`Character.charged_separation`, Upper/Character/ChargedSeparation.lean:24-29):

  (Σ_h f(A_h))·M^{pX} ≤ 5M·f(shared A).

### Step B: the shared-tag inequality (Upper/Character/Tag.lean:24-35)

For every spectral point with pX > 0:

  (Σ_i f(A_i)^{1/pX})^{pX} ≤ f(shared A).

Proof (`tag_count_fiber`, Upper/Character/TagFinite.lean:52-85):
1. shared(A)^{⊗N} is shared over all words w ∈ [s]^N of B_w = ⊗_j A_{w_j}.
2. Restrict to the words of one type c. This is a restriction to a fiber of size multinomial(N; c), and every B_w in the fiber has value ∏ f(A_i)^{c_i}.
3. Step A gives multinomial(N;c)^{pX}·∏ f(A_i)^{c_i} ≤ 5·f(shared A)^N.
4. Take N-th roots and N → ∞ (`tag_optimized_of_fiber_bounds`, TensorSpectrum/TagOptimized.lean:51-58). This gives e^{pX·H(q)}∏ f(A_i)^{q_i} ≤ f(shared A), and the best q yields the ℓ^{1/pX}-sum.

This is the method of types, and it is standard once Step A is available.

### Step C: two explicit degenerations of polynomial multiplication

Both are proved by an explicit restriction followed by a "weighted limit" (a one-parameter torus).

- **Determinant filtration** (Upper/PolynomialFiltration.lean:27-33, 69-98, 138-140, 179-185, 209-229):

  C(a+1, b+2) ⊗ dotX(2) ⊵ shared( C(a+1,b+3), C(a+1,b+1) ).

  The Y basis is changed to S_0..S_{b+1}, W_{b+1} plus the kernel vectors W_j − S_{j+1}. This is the "uw − vs" filtration of paper (E) Lemma 4.1. The weights are Y: 0/−1 and Z: 0/+1, and the only cross block has weight 1. Lean packages it as `determinant_graded_le` (Upper/Character/PolynomialDegeneration.lean:31-33): f(shared(C(a+1,b+3), C(a+1,b+1))) ≤ 2^{pX} f(C(a+1,b+2)).
- **Tripling sectors** (Upper/PolynomialSectors.lean:23-34, 83-86, 346-351; TagPolynomialBranches.lean:88-102):

  C(a, 3h+a−1) ⊵ shared( C(a,h), swapYZ C(a,h) with the X leg reversed, C(a,h) ).

  The weights are +1 on the middle Y interval [h, 2h+a−1) and −1 on the middle Z interval [h+a−1, 2h+a−1). The surviving middle block satisfies x + y' = z' + (a−1), which is polynomial multiplication with the roles of Y and Z exchanged. Lean packages it as `tripling_graded_le` (PolynomialDegeneration.lean:48-51).

### Step D: the row inequalities (Poly.lean:29-64)

Put φ_m(n) := f(C(m+1, n+1))^{1/pX} and ψ_m(n) := (f∘swapYZ)(C(m+1, n+1))^{1/pX}. Steps B and C give:
- (R1) concavity, from B and the determinant filtration (`concave`, Poly.lean:29-44): φ_m(n) + φ_m(n+2) ≤ 2φ_m(n+1).
- (R2) tripling, from B and the tripling sectors (`poly_row`, Poly.lean:46-64): 2φ_m(n) + ψ_m(n) ≤ φ_m(3n+m+2).
- (R3) the rank bound (`polynomial_value_le`, Upper/Character/PolynomialValues.lean:38-40, used as `price_bound`, Poly.lean:69-75): f(C(a,b)) ≤ a+b−1.

These are paper (E)'s Lemmas 4.1 and 4.2. Note: here the profile is not the geometric mean over the six permutations. Lean keeps all six characters f∘π separately (`price f i`, Poly.lean:66-67).

### Step E: where the quadratic form and the 4 come from (Weighted.lean, Rows.lean)

1. `Row.slope` (Rows.lean:42-48): concavity together with tripling gives Δφ(n) ≥ (φ(n)+ψ(n))/(2n+m+2).
2. `paired_secants` (Rows.lean:64-104) uses this slope L for both φ and ψ at a common index, plus log y − log x ≥ (y−x)/y and the AM–HM step 4L/(X+Y) ≤ L/X + L/Y (Rows.lean:96-102). That is where the **4** comes from. Result:

   Δ_b log φ /b + Δ_c log ψ /c ≥ 4/(m+j+b+k+c+2).

   In log-price form, with the factor pX, this is `Increments … pX` (Weighted.lean:20-29).
3. `weighted_growth` (Weighted.lean:78-122) uses the potential

   Φ(n) = P(nA,nB)·C + Q(nA,nC)·B + R(nB,nC)·A

   (P, Q, R are the log-values of three permuted characters). It grows by at least v/(n+3) per step, with v = 4(pX·BC + pY·AC + pZ·AB)/(A+B+C) (lines 87-101). (R3) bounds Φ(n) ≤ (A+B+C)·log(n+3) + const (lines 102-120). The harmonic series then forces v ≤ A+B+C (`growth`, lines 52-73). That is the quadratic form.
4. The cases pX = 0, pY = 0 or pZ = 0 are handled directly by (A−B−C)² ≥ 0 (Poly.lean:104-112).

**Symmetric case.** If pX = pY = pZ = t, the form gives 12t ≤ 9, so t ≤ 3/4 and f(⟨n,n,n⟩) = n^{3t} ≤ n^{9/4} at every spectral point. By §1.3, ω(Coeff) ≤ 9/4.

### What is new relative to the literature (my judgement)

- Standard:
  - Strassen's duality (§1.3);
  - interpolation of degenerations;
  - the method-of-types limit in Step B;
  - the rank-(a+b−1) bound for C(a,b);
  - the field-transfer lemmas.
- New, to my knowledge:
  1. **Step A**, the Fourier-plus-quadratic-weight "charged separation", and the universal shared-leg inequality it gives (Step B). For quantum functionals Step B follows from concavity and additivity of entropy (mine, §3). For an arbitrary spectral point I know no published statement.
  2. The two toric degenerations of polynomial multiplication (Step C). They are elementary, but I do not know them in this form.
  3. The row/growth combinatorics (Steps D and E), which turn (R1)–(R3) into the quadratic form.

  None of the steps is an asymptotic or limiting argument beyond the standard ones.

---

## 3. Tests against known spectral points (mine; numtest/)

**Translation.** For the quantum functional F^θ (Christandl–Vrana–Zuiddam), θ = (θX,θY,θZ) in the simplex, I find:
- F^θ(dotX n) = n^{θY+θZ}, because the X marginal is pure and the Y and Z marginals are uniform. So pX = θY+θZ, pY = θX+θZ and pZ = θX+θY, and pX+pY+pZ = 2.
- The gauge points (flattening ranks) are the vertices: e.g. θ = (1,0,0), the X-flattening rank, gives (pX,pY,pZ) = (0,1,1).

**`character_bound` at these points (by hand, mine).** The left-hand side is linear in θ, so it suffices to check the vertices. At θ = (1,0,0):

  (A+B+C)² − 4A(B+C) = (B+C−A)² ≥ 0.

So every quantum functional satisfies the node. There is equality exactly at a vertex with A = B+C (or its permutations), and at A = B = C the slack is 9 − 8 = 1. Numerically (spectral_test.py, A,B,C ≤ 6, 20 values of θ): the minimum slack is 0.

**The per-character ingredients (R1)–(R3), and Step B itself, at F^θ.**
- C(a,b) is tight, and so is shared(C, C') with per-branch offsets. So F^θ equals Strassen's support functional, i.e. the maximum over distributions P on the support of 2^{θ·H(P)}.
- I computed this by exponentiated-gradient ascent on the simplex, with a Frank–Wolfe duality-gap certificate.
- Coverage:
  - (R1) a ≤ 5, n ≤ 14;
  - (R2) a ≤ 5, h ≤ 4;
  - (R3);
  - Step B on shared(C(a+1,b+3), C(a+1,b+1)) and the determinant chain, a, b ≤ 3;
  - 8 to 20 values of θ (uniform, the vertices, edges and random).

| inequality | min relative slack (point values) | file |
|---|---|---|
| R1 concavity | −1.7e−15 (roundoff; equality cases, e.g. θ=(½,0,½), a=5: F² = 80, 85, 90 is linear) | find_concave.out |
| R2 tripling | −1.8e−15 (equality at the gauge points) | spectral_test.out |
| R3 rank bound | −1.6e−14 (equality at the flattenings) | spectral_test.out |
| Step B shared tag | −7e−16 after re-running at 30 000 iterations (−3.4e−7 at 2 500 iterations was convergence) | tag_test.out |
| determinant chain f(shared) ≤ 2^{p}f(C(a+1,b+2)) | −2e−16 | tag_test.out |
| quadratic form | 0 (equality at A = B+C) | spectral_test.out |

`spectral_test.out` also reports a conservative "certified" slack for R1 that uses upper ends of the duality gap on the left. That figure is about −2e−5, which is the iteration's certificate tolerance and not a violation: `find_concave.out` lists every case below 1e−6 with its point values, and the worst is −1.7e−15. **No known spectral point violates any inequality on the route.** Several of the inequalities are equalities at the gauge points, so the argument is sharp where it can be tested, not loose.

**Brute-force check of the degenerations (degen_test.py, mine).** I re-implemented the maps from the Lean definitions.
- **Charged separation** over F_p, with random A_h of format 2×2×2. Cases: M = 1 (p = 11), M = 2 (p = 11), M = 3 (p = 31), M = 4 (p = 41), M = 5 (p = 101), and the characteristic-dividing case M = 1 in F_5 with L = 4.
  - The restriction of 5M copies, evaluated at t = 1, 2, 3, p−1, equals t^{(g−h)²}·projected exactly.
  - The constant term is exactly ⊕_h A_h ⊗ dotX(M).
  - All cases pass.
- **Determinant filtration** over ℤ, a, b ≤ 5. The basis change gives `determinantAdaptedTensor`; all weights on the support are ≥ 0; the weight-0 part is shared(C(a+1,b+3), C(a+1,b+1)). Pass.
- **Tripling** over ℤ, a, h ≤ 6. The weights are ≥ 0 on the support, and the weight-0 part is the three sectors, with the middle one Y/Z-swapped and X-reversed. Pass.

**ESCALATE?** No refutation was found, so there is nothing to escalate on the numbers. The escalation E2 in NODE-ROOT stands only as "extraordinary claim, every checked step holds" (§6).

---

## 4. Barrier check (mine)

Direction of every degeneration on the route (⊵ means "degenerates to"):

| step | source ⊵ target |
|---|---|
| rank bound (R3) | ⟨a+b−1⟩ (unit tensor) ≥ C(a,b) |
| determinant | C(a+1,b+2) ⊗ dotX(2) ⊵ shared(C(a+1,b+3), C(a+1,b+1)) |
| tripling | C(a,3h+a−1) ⊵ shared(C(a,h), C(a,h)^{YZ}, C(a,h)) |
| separation | 5M·shared(B) ⊵ ⊕_h B_h ⊗ dotX(M) (dotX(M) is a 1×M×M matrix-product piece) |
| duality | from "all f(⟨n,n,n⟩) < f(⟨r⟩)" to ⟨n,n,n⟩^{⊗p} ≤ C·⟨r⟩^{⊗p} |

So the argument runs from unit tensors, through polynomial-multiplication tensors, to tensors containing matrix-product pieces. The final degeneration ⟨r⟩^{⊗p} ⊵ ⟨n,n,n⟩^{⊗p} is produced non-constructively by the Vergleichssatz. The tensor of small asymptotic rank that dominates is literally the unit tensor. The intermediate family is C(a,b) with a → ∞: the growth lemma lets n → ∞ in Φ(n), with A, B, C fixed.

- **Laser-method barriers** (Ambainis–Filmus–Le Gall; Alman–Vassilevska Williams): these are statements about zeroing-outs or monomial degenerations of powers of fixed CW-type tensors (and, in A–VW, of fixed group tensors). Here Step A is a Fourier (non-monomial) degeneration, and the argument never fixes one intermediate tensor. They do not apply formally.
- **Irreversibility barrier** (CVZ): a route through a tensor T gives at best ω ≤ 2·i(T).
  - Up to restriction, C(a,a) sits between the cyclic group tensors of Z_a and Z_{2a−1}.
  - It is tight. Its asymptotic subrank is exactly a: it is ≤ a by flattening, and ≥ a by the tight-support lower bound with P uniform on [a]², whose minimum marginal entropy is log a. Its asymptotic rank is 2a−1. So i(C(a,a)) = log(2a−1)/log a.
  - 2i equals 3.17 at a = 2, 2.33 at a = 64 and 2.10 at a = 10⁶. It drops below 9/4 only for a ≥ 252 (tag_test.out).
  - So no fixed small polynomial tensor can give 9/4, but the family as a whole is not barred, because i → 1.

  I infer that the argument is consistent with the barriers only because it is genuinely asymptotic in a, and it is.

  (Not checked here: I recall that Alman–Vassilevska Williams also prove limits for the universal method on cyclic group tensors T_{Z_m}. Barriers of the irreversibility type for this family weaken as m → ∞, as computed above. I did not verify whether their bound is uniform in m. If it were uniform and above 9/4, it would conflict with this route. An expert should confirm this point.)
- **Spectral constraints in general.** No published theorem says that some spectral point has pX+pY+pZ > 9/4. The only explicit points known over ℂ (quantum functionals) have value 2. So the node contradicts no known fact; it is a new universal constraint on Δ.

---

## 5. Characteristic and field transfer

- **Fourier weights.** `Fourier.exists_weights` (MatrixExponent/Fourier.lean:15-52) picks L = 5M, or L = 5M−1 when 5M = 0 in `Coeff`. The two numbers are coprime, so one of them is nonzero in every characteristic. It uses a primitive L-th root of unity (`HasEnoughRootsOfUnity`, which holds since `Coeff` is algebraically closed and L ≠ 0) and w_r = 1/L for r < L, and 0 otherwise. Since 3M ≤ L, no phase 0 < |φ| < 3M is ≡ 0 mod L. This is correct; I checked it by hand and in degen_test for the characteristic-5 case.
- **Infinite field.** Interpolation and the rank of C(a,b) need many distinct nonzero nodes (`exists_nonzero_nodes`, Coefficients.lean:54-58, which requires `Infinite`). That holds since `Coeff` is algebraically closed. Over a small finite field the rank of C(a,b) exceeds a+b−1, which is why the work is done over the closure.
- **Transfer.** `discrete_bound F` (UpperBound.lean:31-38):
  1. `small_field` takes the prime field K (ZMod p or ℚ, both in `Type`).
  2. Two applications of `exponent_extension` give exponent F = exponent K = exponent (AlgebraicClosure K).
  3. `closed_fulfills` (via the ε-chosen `Coeff`) finishes.

  `exponent_extension` (FieldExtension.lean:89-97) proves **both** inequalities:
  - up: a rank decomposition maps along K → F (`hr.map`);
  - down: `descend_saving` (FieldExtension.lean:63-70), where `finiteExtensionRank` moves to a finite extension L and `descendRank` costs [L:F]², which is absorbed by powers.

  This is Schönhage's classical fact that ω depends only on the characteristic. The children `finiteExtensionRank` and `descendRank` were not opened.
- `of_prime_fields` (Rectangle.lean:85-96) belongs to the lower-bound side. The upper bound `Rectangle.upper` and `MatrixExponent.upper_bound` are unconditional.

---

## 6. Status table and hand-off

| item | file:line | status |
|---|---|---|
| Character, TensorClass, restriction | Upper/Tensor/Semiring.lean:229; Base.lean:27,122,159 | read; standard Strassen semiring |
| degeneration monotonicity | Upper/Character/Degeneration.lean:70 | proof read top level; interpolation child statement only (SeparationInterpolation.lean:151) |
| Vergleichssatz `strictComparison` | Spectrum/Comparison.lean:215 | statement and top-level proof read; children `catalyst_of_no_state`, `exists_nnreal_character_of_nonempty_stateSet` not opened; standard |
| `exponent_le_of_characters`, `coeff_discrete` | Rectangle/CharacterRank.lean:71,106 | read |
| charged separation | Upper/Separation.lean:273; ChargedSeparation.lean:24 | read; **re-verified by brute force** |
| Fourier weights | Fourier.lean:15 | read in full; correct in all characteristics |
| shared-tag inequality | Upper/Character/Tag.lean:24; TagFinite.lean:52; TagOptimized.lean:51 (statement) | read; method of types |
| determinant filtration | PolynomialFiltration.lean:138,226; PolynomialDegeneration.lean:31 | read; **brute-forced** |
| tripling sectors | PolynomialSectors.lean:23-86,346; PolynomialDegeneration.lean:48 | read; **brute-forced**; `triplingPolynomialFamily` internals (PolynomialSectorFamily.lean) not opened |
| R1/R2/R3, `character_bound` | Rectangle/Poly.lean:29,46,69,97 | read in full |
| growth lemma | Rectangle/Weighted.lean:1-124; Rows.lean:35-104 | read in full; elementary |
| field transfer | UpperBound.lean:14-47; FieldExtension.lean:55-100; Rectangle.lean:21-29 | read; children `finiteExtensionRank`, `descendRank`, `specializeRank` not opened |

**The one lemma for an expert first:** `Character.shared_tag_optimized_of_pos` (Upper/Character/Tag.lean:24), together with its engine `finite_charged_separation` (Separation.lean:273).

The claim is: for every point of Strassen's asymptotic spectrum, f(Σ_h A_h with shared X leg) ≥ (Σ_h f(A_h)^{1/pX})^{pX}.

This is the single new universal inequality. I verified its degeneration by brute force, I confirmed it at all quantum functionals, and its derivation is short. If it is right, then Steps C–E (also checked) give ω ≤ 9/4 by elementary means. So an expert in asymptotic spectra should decide in about ten minutes whether "5M copies of the shared sum degenerate to ⊕A_h ⊗ ⟨1,1,M⟩-pairing" is really new and true. My brute-force check says it is true for the explicit maps.

The second check is (R2) tripling, which is where the factor 3 and hence 3/4 enter.

---

## 7. Oddities

1. **The claim is extraordinary, but nothing failed.** Every inequality on the route is an equality at some gauge point, so the bound is tight where it can be tested.
2. Upper/* is proved for an ε-chosen field (Coefficients.lean:43-52). This is valid. Note that `closed_laws` requires `K : Type`, and the transfer uses ZMod p, ℚ and their closures, all in `Type`.
3. The shared-tag inequality is only for a shared **X** leg. The other legs are handled through the six `permuted` characters, whose (pX,pY,pZ) assignments I checked at PermutationPowers.lean:57-58.
4. The fixed factor 5 in the separation is removed by a power limit (TagOptimized). That is correct.
5. There is a parallel copy of `character_bound` at Integral/WeightedGrowth.lean:98, used by Integral/UpperBound.lean:291 (rectangular route). I did not open it.
6. NODE-ROOT's description of the profile as P(a,b) = ∏_π λ_π^{1/(6t)} (paper E) differs from the Lean, which works per permuted character. This is harmless.

## 8. Coverage

Read in full:
- Rectangle/Poly.lean, Rectangle/Weighted.lean, Rectangle/CharacterRank.lean;
- Upper/Separation.lean, Upper/Character/Tag.lean, ChargedSeparation.lean, TagFinite.lean, Degeneration.lean, DotsPower.lean;
- Upper/Tensor/Base.lean, Upper/PolynomialTensor.lean, Upper/TagPolynomialBranches.lean, Upper/PolynomialFiltration.lean;
- Fourier.lean, Coefficients.lean, UpperBound.lean, Rectangle.lean.

Read partially:
- Upper/Tensor/Semiring.lean (whole file, blank lines skipped);
- Upper/PolynomialSectors.lean:20-140, 250-360; Upper/Character/Dots.lean:15-60 plus greps at 150, 229, 254, 318;
- Upper/Character/PolynomialDegeneration.lean:31-58; SeparationInterpolation.lean:149-165; LocalTensor.lean:10-20;
- Rows.lean:30-130; Spectrum/Comparison.lean:1-40, 195-260; Rectangle/Support.lean:1-30, 50-124; FieldExtension.lean:55-100;
- ComplexTensor.lean:1-60; TagOptimized.lean:51-67; PermutationPowers.lean:57-63; PolynomialValues.lean:38-44.

Not opened: PolynomialSectorFamily.lean, PolynomialWeightFamily.lean, TagTensorWords.lean, TagHeterogeneous.lean (beyond grep), Permutations.lean, TensorSpectrum/* internals, Integral/*, Specialization.lean, Bilinearize.lean.
